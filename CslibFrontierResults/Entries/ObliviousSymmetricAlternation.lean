/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.O2P
import CslibFrontier.Computability.Complexity.Classes.O2P.ChakaravarthyRoy
import CslibFrontier.Computability.Complexity.Classes.S2P.Time

/-!
# Collected results: oblivious symmetric alternation (`O₂P`, `S₂TIME`, `O₂TIME`)
-/

register_result "chakaravarthy-roy-o2p-collapse" where
  title := "Chakaravarthy–Roy: if SAT is in P/poly then PH collapses to O₂P, and NP ⊆ P/poly \
    iff PH = O₂P"
  topic := "structural complexity"
  sources := [
    { paper := ChakaravarthyRoy2006, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.SigmaP_two_subset_O2P_of_SAT,
    Cslib.Complexity.PH_eq_O2P_of_SAT,
    Cslib.Complexity.NP_subset_PPolyOn_iff_PH_eq_O2P,
    Cslib.Complexity.SAT_mem_PPolyOn_iff_SAT_mem_O2P
  ]
  corollaries := [
    Cslib.Complexity.O2P_subset_S2P,
    Cslib.Complexity.O2P_subset_PPolyOn,
    Cslib.Complexity.mem_O2P_of_mem_S2P_take
  ]
  scope := "Conditional on SAT ∈ PPolyOn encCNF (equivalent to NP ⊆ P/poly) for \
    SigmaP_two_subset_O2P_of_SAT and PH_eq_O2P_of_SAT; unconditional for the biconditionals \
    NP_subset_PPolyOn_iff_PH_eq_O2P and SAT_mem_PPolyOn_iff_SAT_mem_O2P, parameterized over \
    arbitrary binary encodings enc : α ↪ List Bool. O₂P is defined via polynomial-time multi-tape \
    Turing machine verifiers (ComputableInPolyTime) with oblivious witness pairs (y_n, z_n) \
    depending only on n = |enc a|; PPolyOn uses nonuniform De Morgan Boolean circuits. Corollary \
    mem_O2P_of_mem_S2P_take records the prefix-packing lemma from GajulapalliLiVolkovich2024."
  review := .recorded
  reviewNote := "Primary PDF of ChakaravarthyRoy2006 was not inspected locally; exact internal \
    theorem numbers remain to be verified before raising review status. Six-point statement check \
    in https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7494534349."

register_result "li-o2e-eq-s2e" where
  title := "Li: linear-exponential oblivious symmetric alternation equals symmetric exponential \
    time (O₂E = S₂E)"
  topic := "structural complexity"
  sources := [
    { paper := Li2024, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Complexity.O2E_eq_S2E]
  scope := "Unconditional on bit strings (encBits). S2TIME and O2TIME are defined via linear-time \
    and linear-space multi-tape TM verifiers (ComputableInO on encCertTriple) for every \
    certificate length L ≥ c * t n + c, and S2E / O2E are the unions over c : ℕ of time bounds \
    2 ^ (c * n). Proves O2E encBits = S2E encBits by packing all 2 ^ n witnesses at input length \
    n into a single oblivious witness."
  review := .recorded
  reviewNote := "Primary PDF of Li2024 was not inspected locally; exact internal theorem numbers \
    remain to be verified before raising review status. Six-point statement check in \
    https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7494534349."

register_result "gajulapalli-li-volkovich-o2time-size-sq" where
  title := "Gajulapalli–Li–Volkovich: O₂TIME(t) is contained in nonuniform circuit size \
    O((t(n) + n + 1)²)"
  topic := "structural complexity"
  sources := [
    { paper := GajulapalliLiVolkovich2024, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Complexity.O2TIME_subset_SIZE_sq]
  corollaries := [
    Cslib.Complexity.mem_S2P_iff_exists_mem_S2TIME,
    Cslib.Complexity.mem_O2P_iff_exists_mem_O2TIME
  ]
  scope := "Unconditional for every time bound t : ℕ → ℕ on bit strings (encBits). Hardwiring the \
    oblivious witnesses (y_n, z_n) of length c * t n + c into the quadratic-size De Morgan \
    tableau simulation of the linear-time multi-tape verifier yields circuits in \
    SIZE (fun n => C * (t n + n + 1) ^ 2)."
  review := .recorded
  reviewNote := "Primary PDF of GajulapalliLiVolkovich2024 was not inspected locally; exact \
    internal theorem numbers remain to be verified before raising review status. Six-point \
    statement check in \
    https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7494534349."
