/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.CeqP.QuantumCollapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP
import CslibFrontier.Computability.Complexity.Classes.Promise.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP

/-!
# `ZPP^NP`, `S₂P`, promise self-reduction, and `C=P` / `PP` collapse results
-/

register_result "zachos-heller-bpp-subset-zpp-np" where
  title := "BPP is contained in ZPP^NP (via RP^SAT ∩ coRP^SAT ⊆ Σ₂ ∩ Π₂)"
  topic := "randomized complexity"
  sources := [
    { paper := ZachosHeller1986, theorem := unverified, locator := unverified },
    { paper := Lautemann1983, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.BPP_subset_RPWithOracle_image_SAT,
    Cslib.Complexity.BPP_subset_coRPWithOracle_image_SAT,
    Cslib.Complexity.BPP_subset_ZPPWithOracle_image_SAT,
    Cslib.Complexity.ZPPWithOracle_subset_SigmaP_two_inter_PiP_two
  ]
  review := .recorded
  scope := "For every instance encoding enc, BPP enc ⊆ RPWithOracle (encCNF '' SAT) enc and \
    coRPWithOracle (encCNF '' SAT) enc, hence BPP enc ⊆ ZPPWithOracle (encCNF '' SAT) enc ⊆ \
    SigmaP 2 enc ∩ PiP 2 enc in the seeded multi-tape oracle Turing machine model."

register_result "zpp-oracle-lowness" where
  title := "Oracle lowness of ZPP for RP, coRP, ZPP, and P"
  topic := "randomized complexity"
  sources := [
    { paper := Gill1977, theorem := unverified, locator := unverified },
    { paper := Zachos1988, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.RPWithOracle_eq_RP_of_mem_ZPP,
    Cslib.Complexity.coRPWithOracle_eq_coRP_of_mem_ZPP,
    Cslib.Complexity.ZPPWithOracle_eq_ZPP_of_mem_ZPP,
    Cslib.Complexity.PWithOracle_subset_ZPP_of_mem_ZPP,
    Cslib.Complexity.RPWithOracle_eq_RP_iff,
    Cslib.Complexity.ZPPWithOracle_eq_ZPP_iff,
    Cslib.Complexity.PWithOracle_subset_ZPP_iff
  ]
  review := .recorded
  scope := "For every bit-string oracle O ∈ ZPP encBits and every instance encoding enc, \
    RPWithOracle O enc = RP enc, coRPWithOracle O enc = coRP enc, ZPPWithOracle O enc = ZPP enc, \
    and PWithOracle O enc ⊆ ZPP enc, with exact iff characterizations on encBits."

register_result "sat-corp-self-reduction-collapse" where
  title := "SAT ∈ coRP (and promise-coRP reductions) collapse NP and coNP to ZPP"
  topic := "randomized complexity"
  sources := [
    { paper := Ko1982, theorem := unverified, locator := unverified },
    { paper := AroraBarak09, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle,
    Cslib.Complexity.SAT_mem_ZPP_of_mem_coRP,
    Cslib.Complexity.NP_eq_ZPP_of_SAT_mem_coRP,
    Cslib.Complexity.coNP_eq_ZPP_of_SAT_mem_coRP,
    Cslib.Complexity.PromiseProblem.NP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP,
    Cslib.Complexity.PromiseProblem.coNP_eq_ZPP_of_rpReducible_SAT_of_mem_PromiseCoRP
  ]
  review := .recorded
  scope := "Uniform zero-error downward self-reduction of SAT under a one-sided promise oracle \
    (SAT_mem_ZPPWithPromiseOracle_of_mem_coRPWithPromiseOracle) and its unrelativized collapse \
    consequences: SAT ∈ coRP encCNF (or a randomized one-sided reduction from SAT to a \
    PromiseCoRP problem) yields NP enc = ZPP enc and coNP enc = ZPP enc for every encoding enc."

register_result "cai-s2p-subset-zpp-np" where
  title := "Cai's theorem: S₂P is contained in ZPP^NP"
  topic := "structural complexity"
  sources := [
    { paper := Cai2007, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.S2P_subset_ZPPNP,
    Cslib.Complexity.S2P_subset_ZPPWithOracle_image_SAT,
    Cslib.Complexity.MA_subset_ZPPNP,
    Cslib.Complexity.BPP_subset_ZPPNP,
    Cslib.Complexity.ZPPNP_subset_SigmaP_two_inter_PiP_two
  ]
  review := .recorded
  scope := "For every instance encoding enc, S2P enc ⊆ ZPPNP enc = ZPPWithOracle (encCNF '' SAT) \
    enc ⊆ SigmaP 2 enc ∩ PiP 2 enc, proved via pairwise-independent hashing, prefix witness \
    extraction, and Cai's halving-round zero-error NP-oracle algorithm."

register_result "cai-zpp-np-fixed-poly-circuit-lower-bound" where
  title := "ZPP^NP has languages outside every fixed polynomial circuit size bound"
  topic := "circuit complexity"
  sources := [
    { paper := Cai2007, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.exists_mem_ZPPNP_notMem_SIZE
  ]
  review := .recorded
  scope := "Unconditional fixed-polynomial Boolean circuit lower bound: for every degree k, there \
    exists a language L ∈ ZPPNP encBits not contained in SIZE (fun n => c * (n + 1) ^ k) for any \
    constant c, derived from S2P_subset_ZPPNP and the S₂P fixed-polynomial circuit lower bound."

register_result "ceqp-pp-nonuniform-quantum-collapses" where
  title := "Non-uniform collapses of C=P, PP, NQP, P^PP, QMA, and PH"
  topic := "counting complexity"
  sources := [
    { paper := FennerGreenHomerPruim1999, theorem := unverified, locator := unverified },
    { paper := Vinodchandran2005, theorem := unverified, locator := unverified },
    { paper := KoeblerWatanabe1998, theorem := unverified, locator := unverified },
    { paper := Cai2007, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.CeqP_subset_PPolyOn_iff_PP_subset_PPolyOn,
    Cslib.Complexity.coCeqP_subset_PPolyOn_iff_PP_subset_PPolyOn,
    Cslib.Complexity.NQP_subset_PPolyOn_iff_PP_subset_PPolyOn,
    Cslib.Complexity.PWithPPOracle_subset_PPolyOn_iff_PP_subset_PPolyOn,
    Cslib.Complexity.PP_eq_MA_of_PP_subset_PPolyOn,
    Cslib.Complexity.PH_eq_MA_of_PP_subset_PPolyOn,
    Cslib.Complexity.PWithPPOracle_eq_MA_of_PP_subset_PPolyOn,
    Cslib.Complexity.QMA_eq_MA_of_PP_subset_PPolyOn,
    Cslib.Complexity.PH_eq_ZPPNP_of_NP_subset_PPoly
  ]
  review := .recorded
  scope := "Five-way non-uniform equivalence (C=P, coC=P, NQP, P^PP, SharpSATExact ⊆ P/poly ↔ \
    PP ⊆ P/poly), collapses PP = PH = P^PP = QMA = MA under PP ⊆ P/poly for arbitrary encodings, \
    and the Köbler–Watanabe / Cai collapse NP ⊆ P/poly → PH = ZPP^NP."
