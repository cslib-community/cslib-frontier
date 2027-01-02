/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Formula
import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.PHP
import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Proof

/-!
# Collected results: one-sided Tait-style `TC⁰`-Frege PHP refutation and stretched-exponential
separation from `AC⁰`-Frege
-/

register_result "tc0-frege-pigeonhole-separation" where
  title := "Depth-3 polynomial-size one-sided Tait-style TC⁰-Frege refutations of PHP^{n+1}_n and \
    stretched-exponential separation from AC⁰-Frege"
  topic := "proof complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.PL.TC0Frege.pigeonhole_refutableInDepthAndSize,
    Cslib.Logic.PL.TC0Frege.stretchedExponential_separation_from_DMFrege,
    Cslib.Logic.PL.TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole
  ]
  corollaries := [
    Cslib.Logic.PL.TC0Frege.polynomiallyBounded_phpSizeBound,
    Cslib.Logic.PL.PHP.DMFrege.IsProof.toTC0Frege,
    Cslib.Logic.PL.CNF.exists_tc0frege_refutation_iff_not_satisfiable
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against background inspiration BonetPitassiRaz2000 author copy siam3.pdf \
    (https://www.cs.upc.edu/~bonet/revistas/siam3.pdf, SHA-256 5a8a5c3f: §2 Defs. 2.1–2.2 \
    printed pp. 1944–1945 / PDF pp. 6–7, proof of Claim 7.41 final paragraph printed p. 1964 \
    / PDF p. 26). Opened TCFormula, TC0Frege.IsRule, rules_sound, proofSize, \
    RefutableInDepthAndSize, phpSizeBound, and all primary + corollary theorems; confirmed \
    original := true attribution (sources := [] since BonetPitassiRaz2000 is background \
    inspiration rather than a formalized endpoint) and exact PHP^{n+1}_n clause match across \
    both sides of the separation."
  scope := "Library-original formalization for the stated one-sided Tait-style bounded-depth \
    threshold Frege calculus (TCFormula / TC0Frege, defined directly via LineProof) with ordered \
    input lists, pushed-down negation, and six one-sided recursive threshold axiom schemata, where \
    proof size (TC0Frege.proofSize) counts syntax-tree nodes treating each indexed threshold gate \
    (TCFormula.atLeast) as a single symbol. Inspired by Bonet–Pitassi–Raz (2000, §2 Defs. \
    2.1–2.2, pp. 1944–1945, and final paragraph of the proof of Claim 7.41, p. 1964), where §2 \
    defines a two-sided calculus with unordered multiset gate inputs, separate negation and binary \
    parity (⊕_0, ⊕_1) connectives, and left/right threshold rules, and on p. 1964 Claim 7.41 \
    proves modular-residue cancellation while the final paragraph of its proof invokes efficient \
    TC⁰-Frege PHP proofs as background without supplying this explicit depth-3 construction or its \
    constants. Proves soundness, depth-1 linear-line simulation of Resolution (via \
    CNF.IsProof.dmFrege), depth-1 completeness on unsatisfiable CNFs, depth- and size-preserving \
    embedding of AC⁰-Frege (PHP.DMFrege.IsProof.toTC0Frege), and an explicit original depth-3, \
    2000 * (n + 2)^5 tree-node-count TC0Frege refutation of PHP^{n+1}_n \
    (pigeonhole_refutableInDepthAndSize). Combines this upper bound directly with the existing \
    Lean bounded-depth AC⁰-Frege lower bound in BoundedDepthPHP.lean \
    (PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation and \
    exists_forall_pow_lt_proofSize_of_pigeonhole_refutation, whose background sources \
    Pitassi–Beame–Impagliazzo 1993 and Krajíček–Pudlák–Woods 1995 use different proof systems, \
    PHP variants, and depth/size conventions) to establish the unconditional stretched-exponential \
    separation and non-polynomial-simulation between bounded-depth DMFrege and depth-3 TC0Frege \
    on the same PHP^{n+1}_n clauses."
