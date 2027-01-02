/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver

/-!
# Collected results: native polynomial-time Zhuk solver for finite-domain WNU CSPs
-/

register_result "fin-csp-zhuk-solver" where
  title := "Native polynomial-time Zhuk solver for finite-domain WNU CSPs"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.multiSortedCSP_mem_P_of_specialWNU,
    Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_of_hasWNU,
    Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_of_hasWNUOnCore
  ]
  review := .recorded
  scope := "Independent formalization of the native polynomial-time Zhuk tractability solver for \
    finite-domain CSPs admitting a weak near-unanimity polymorphism on a core (referencing \
    verified BartoKozik2012, BartoKrokhinWillard2017, Bodirsky2026, BurrisSankappanavar1981, and \
    Chen2006CSP keys in module docstrings as background algebraic CSP context only). Covers: \
    (1) multiSortedCSP_mem_P_of_specialWNU — uniform multi-tape ComputableInPolyTime Boolean \
    satisfiability decider for bounded-arity special-WNU MultiSortedCSP instances via \
    once-at-entry scope deduplication, precomputed finite template tables, lexicographic (M, H) \
    current-box deficit recursion, cycle-consistency and Subgen_w irreducibility pruning, \
    Types 1-3 nonlinear reductions, Step 3 K* Condition 3 pins, and Step 4 affine-frame linear \
    hyperplane and active-pin shrunk-projection cuts; \
    (2) exactCSPSAT_mem_P_of_hasWNU — native P (encCSP encRel encNat) tractability for every \
    fixed finite constraint language admitting an idempotent WNU polymorphism of arity k >= 2 \
    via special-WNU existence and CycleConsistency.exactCSPSAT_mem_P_of_multiSortedSolver; and \
    (3) exactCSPSAT_mem_P_of_hasWNUOnCore — native P tractability under HasWNUOnCore (exact \
    tractable dual to WNUHardness.npComplete_of_not_hasWNUOnCore). \
    Narrow upstream reuse extensions in Affine/MultiPrime.lean, CycleConsistency.lean, \
    Irreducible.lean, MultiSortedLinear/PolyTime.lean, FieldOps/Algebra.lean, \
    FieldOps/AffineCoset.lean, FieldOps/AffineCosetFinrank.lean, IdemAlg.lean, \
    Rectangularity.lean, ZMod/PrimeSplitting.lean, ZMod/SubgroupEquations.lean, and \
    ZMod/ValEq.lean are consumed directly; all \
    internal solver records and helper modules stay private under ZhukSolver/. \
    Combined dichotomy assembly (Dichotomy.lean) and ROADMAP updates are outside scope."
