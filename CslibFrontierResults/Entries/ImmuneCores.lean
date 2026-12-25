/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Immune.PolySpaceCore
import CslibFrontier.Computability.Complexity.Classes.Immune.CoreDensity

/-!
# Collected results: `PSPACE` complexity cores and core density (`APT`)
-/

register_result "pspace-complexity-cores" where
  title := "Polynomial-space complexity cores and decidable proper cores"
  topic := "complexity classes"
  sources := [
    { paper := Lynch1975,
      theorem := unverified,
      locator := unverified },
    { paper := OrponenSchoening1986,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.isPolySpaceCore_iff_isComplexityCore,
    Cslib.Complexity.notMem_PSPACE_iff_exists_infinite_isPolySpaceCore,
    Cslib.Complexity.exists_infinite_isDecidable_isPolySpaceCore,
    Cslib.Complexity.exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore,
    Cslib.Complexity.PolyTimeHard.exists_infinite_isPolySpaceCore_EXPSPACE
  ]
  review := .recorded
  scope := "Extends the machine-level and class-level complexity-core correspondence to PSPACE \
    over binary multi-tape Turing machines with finite state sets: for any decidable problem under \
    an arbitrary encoding enc, machine-level polynomial-space cores (IsPolySpaceCore) coincide \
    with PSPACE complexity cores (IsComplexityCore (PSPACE enc)). Every problem outside PSPACE \
    has an infinite proper polynomial-space core; for any decidable bit-string problem A ∉ PSPACE \
    (encBits), a delayed diagonalization over space-budgeted universal simulations builds an \
    EXPSPACE selector (selected d) whose intersection A ∩ selected d is an infinite decidable \
    proper PSPACE-core, instantiated unconditionally from PSPACE ⊊ EXPSPACE. The source theorem \
    numbers and locators in Lynch1975 and OrponenSchoening1986 have not been checked against the \
    original texts."

register_result "orponen-schoening-core-density" where
  title := "Core density, almost polynomial time (APT), paddability, and maximal cores"
  topic := "complexity classes"
  sources := [
    { paper := OrponenSchoening1986,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.mem_APT_iff_exists_mem_P_compl_mem_SPARSE,
    Cslib.Complexity.exists_mem_APT_notMem_P,
    Cslib.Complexity.notMem_APT_iff_exists_notMem_SPARSE_isPolyTimeCore,
    Cslib.Complexity.exists_mem_E_notMem_SPARSE_isPolyTimeCore_of_notMem_APT,
    Cslib.Complexity.Paddable.mem_P_of_mem_APT,
    Cslib.Complexity.TQBF_paddable,
    Cslib.Complexity.isMaximalCore_P_iff_exists_union_compl,
    Cslib.Complexity.Paddable.not_isMaximalCore_P
  ]
  review := .recorded
  scope := "Defines APT (almost polynomial time) at the binary multi-tape Turing machine level \
    and proves equivalence with having polynomial-time subsets B₁ ⊆ A and B₀ ⊆ Aᶜ with co-sparse \
    union (equivalently a co-sparse P-domain). Shows P-printable sets lie in P ∩ SPARSE, every \
    decidable tally language lies in APT, and P ⊊ APT unconditionally via a tally set in EXP. \
    Proves the Orponen–Schöning core-density equivalence (a decidable problem under any encoding \
    lies outside APT iff it has a non-sparse polynomial complexity core), plus an E-decidable \
    non-sparse core construction on encBits, collapse of paddable APT sets to P (with paddability \
    of TQBF and conditional non-sparse cores for SAT, ThreeSAT, and TQBF), and characterization \
    plus non-existence of maximal P-cores for paddable non-P sets with a total polynomial-time \
    decoder. Specific theorem numbers and page locators in OrponenSchoening1986 are unverified."
