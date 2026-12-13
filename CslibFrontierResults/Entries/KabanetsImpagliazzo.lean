/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification

/-! # The Kabanets–Impagliazzo derandomization-to-circuit-lower-bounds theorem -/

register_result "kabanets-impagliazzo" where
  title := "Kabanets–Impagliazzo: PIT derandomization implies NEXP ⊄ P/poly or permanent \
    circuit lower bounds"
  topic := "circuit complexity"
  sources := [
    { paper := KabanetsImpagliazzo2004, theorem := unverified, locator := unverified },
    { paper := AroraBarak09, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_IntPIT_mem_NSUBEXP,
    Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_PIT_mem_NSUBEXP,
    Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_IntPIT_mem_NP,
    Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_PIT_mem_NP,
    Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_IntPIT_mem_P,
    Cslib.Circuits.Arithmetic.kabanets_impagliazzo_of_PITInP
  ]
  corollaries := [
    Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP,
    Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP,
    Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NP_of_IntPIT,
    Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_coNP_of_IntPIT,
    Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_zeroOnePermanent_subset_of_IntPIT,
    Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP,
    Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP,
    Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_hasSubexp,
    Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_hasSubexp,
    Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NP,
    Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_coNP,
    Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_zeroOnePermanent_subset,
    Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_PIT_mem_NSUBEXP,
    Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_PIT_mem_NSUBEXP
  ]
  scope := "Combines NEXP ⊆ P/poly ⇒ NEXP = MA ⊆ PH ⊆ P^{bitGraph ZeroOnePermanent} with \
    oracle lowness (P^{NP ∩ coNP} ⊆ NP and P^{NSUBEXP ∩ coNSUBEXP} ⊆ NSUBEXP), NEXP ⊄ NSUBEXP, \
    and Laplace-expansion verification of the 0/1 permanent. Under IntPIT ∈ NSUBEXP or \
    PIT ∈ NSUBEXP, either some language in NEXP encBits is outside PPoly or permFamily ℤ lacks \
    integer arithmetic circuits of polynomial encoded bit size (HasPolyBitSizeIntCircuits, \
    equivalent by hasPolyBitSizeIntCircuits_iff_signType to poly-size circuits with constants \
    in {0, 1, -1}). Under IntPIT ∈ NP, PIT ∈ NP, IntPIT ∈ P, or PITInP, either NEXP ⊄ PPoly or \
    permFamily ℤ lacks integer arithmetic circuits of subexponential bit size \
    (HasSubexpBitSizeIntCircuits, which strengthens ¬ HasPolyBitSizeIntCircuits via \
    HasPolyBitSizeIntCircuits.subexp). Unrestricted VP ℤ charges gates without bounding constant \
    bit lengths and is not separated by these statements alone; primary PDF locators remain \
    unverified offline."
