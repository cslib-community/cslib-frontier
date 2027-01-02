/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness

/-!
# Collected results: soundness of nonlinear and linear-hyperplane domain reductions
-/

register_result "fin-csp-zhuk-soundness" where
  title := "Soundness of nonlinear and linear-hyperplane domain reductions for finite-domain CSPs"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.MultiSortedCSP.soundness_binAbs_or_center,
    Cslib.Complexity.FinCSP.MultiSortedCSP.soundness_pc_quotient,
    Cslib.Complexity.FinCSP.MultiSortedCSP.soundness_linear_hyperplane,
    Cslib.Complexity.FinCSP.MultiSortedCSP.proj_preserved_of_binAbs_or_center,
    Cslib.Complexity.FinCSP.MultiSortedCSP.proj_preserved_of_pc_quotient,
    Cslib.Complexity.FinCSP.MultiSortedCSP.allCoversSolutionSet_subset_of_isWeakeningOf,
    Cslib.Complexity.FinCSP.affineFrame_eq_univ_iff,
    Cslib.Complexity.FinCSP.IsEmptyFullOrCodimOne.nonempty_iff_exists_single
  ]
  review := .recorded
  scope := "Independent formalization of soundness for nonlinear (binary-absorbing, central, and \
    polynomially complete congruence-quotient) and minimal prime-linear hyperplane domain \
    reductions on cycle-consistent, semantically irreducible multi-sorted finite-domain CSP \
    instances invariant under a special weak near-unanimity polymorphism (referencing verified \
    BartoKozik2012, BartoKrokhinWillard2017, and BurrisSankappanavar1981 keys as background \
    algebraic CSP and universal-algebra context only). Covers: (1) satisfiability preservation \
    under binary-absorbing and central subdomain reductions (soundness_binAbs_or_center) and \
    under polynomially complete congruence-quotient reductions at a BAF+CF variable \
    (soundness_pc_quotient); (2) empty, universal, or single-prime codimension-1 affine \
    hyperplane characterization of feasible minimal-linear fibres \
    (soundness_linear_hyperplane); (3) additive-group wnuOp-to-sum projection preservation under \
    both nonlinear reduction classes (proj_preserved_of_binAbs_or_center and \
    proj_preserved_of_pc_quotient); (4) duplicate-free weakening monotonicity of \
    allCoversSolutionSet (allCoversSolutionSet_subset_of_isWeakeningOf); and (5) affine frame \
    universality (affineFrame_eq_univ_iff) and shifted-hyperplane coordinate-axis recovery \
    (IsEmptyFullOrCodimOne.nonempty_iff_exists_single). \
    Internally builds on global strong subalgebras, typed step classification, expanded \
    coverings, typed multi-dividing projections, and IdemAlg.IsCongBridge composition across \
    privately imported submodules under Soundness/. The executable top-level polynomial-time \
    dichotomy solver loop and dichotomy assembly are outside scope."
