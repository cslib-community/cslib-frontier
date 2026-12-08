/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Basic

/-!
# Collected results: canonical `TC⁰`-Frege PHP refutation and separation from `AC⁰`-Frege
-/

register_result "tc0-frege-pigeonhole-separation" where
  title := "Depth-3 polynomial-size TC⁰-Frege refutations of PHP^{n+1}_n and exponential \
    separation from bounded-depth AC⁰-Frege"
  topic := "proof complexity"
  sources := [
    { paper := BonetPitassiRaz2000,
      theorem := "Section 2, Definitions 2.1–2.2 (TC⁰-Frege system)",
      locator := "SIAM J. Comput. 29(6), author copy siam3.pdf (SHA-256 5a8a5c3f), \
        §2, pp. 1944–1945" },
    { paper := MacielPitassi1998, theorem := unverified, locator := unverified },
    { paper := PitassiBeameImpagliazzo1993, theorem := unverified, locator := unverified },
    { paper := KrajicekPudlakWoods1995, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.TC0Frege.pigeonhole_refutableInDepthAndSize,
    Cslib.Logic.PL.TC0Frege.exponential_separation_from_DMFrege,
    Cslib.Logic.PL.TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole
  ]
  corollaries := [
    Cslib.Logic.PL.TC0Frege.polynomiallyBounded_phpSizeBound,
    Cslib.Logic.PL.PHP.DMFrege.IsProof.toTC0Frege,
    Cslib.Logic.PL.CNF.exists_tc0frege_refutation_iff_not_satisfiable
  ]
  review := .recorded
  scope := "Defines canonical bounded-depth threshold Frege (TC⁰-Frege) over unbounded-fan-in \
    De Morgan formulas augmented with exact counting threshold gates Th_k (TCFormula.atLeast), \
    corresponding to the recursive threshold axiomatization of Bonet–Pitassi–Raz (SIAM J. Comput. \
    29(6), §2 Definitions 2.1–2.2, pp. 1944–1945) in Tait-style disjunction form (without \
    separate Mod_q gates). Proves soundness, completeness on unsatisfiable CNFs, depth- and \
    size-preserving embedding of AC⁰-Frege (PHP.DMFrege.IsProof.toTC0Frege), an explicit depth-3 \
    O((n + 1)^5)-symbol TC⁰-Frege refutation of CNF.pigeonhole (n + 1) n, and—combining with the \
    stretched-exponential bounded-depth AC⁰-Frege lower bound in BoundedDepthPHP.lean—an \
    unconditional exponential separation between bounded-depth AC⁰-Frege and depth-3 TC⁰-Frege on \
    PHP^{n+1}_n. Proof size counts syntax-tree symbols (TC0Frege.proofSize). Full texts of \
    MacielPitassi1998, PitassiBeameImpagliazzo1993, and KrajicekPudlakWoods1995 were not \
    inspected locally."
