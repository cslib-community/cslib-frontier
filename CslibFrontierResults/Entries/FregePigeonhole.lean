/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Frege.Pigeonhole

/-!
# Collected results: polynomial-size Frege refutations of PHP and separation from resolution
-/

register_result "buss-frege-pigeonhole-separation" where
  title := "Buss: polynomial-size Frege refutations of the pigeonhole principle and exponential \
    separation from resolution"
  topic := "proof complexity"
  sources := [
    { paper := Buss1987,
      theorem := "Main Theorem 7 and Theorem 10",
      locator := "Journal of Symbolic Logic 52(4), 1987, §2 (pp. 917–918), §3 (p. 918), \
        §4 Lemmas 5–6 and Main Theorem 7 (pp. 923–925), Theorem 10 (p. 926)" },
    { paper := BeamePitassi1996,
      theorem := "Theorem 2",
      locator := "FOCS 1996, §2 and §3 Theorem 2 (p. 276)" },
    { paper := Haken1985,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.exists_frege_refutation_pigeonhole_poly,
    Cslib.Logic.PL.CNF.frege_pigeonhole_poly_and_resolution_exp,
    Cslib.Logic.PL.CNF.two_pow_le_of_forall_frege_refutableInSize_pigeonhole,
    Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole,
    Cslib.Logic.PL.CNF.frege_exponential_separation_resolution
  ]
  scope := "Buss (1987) counts printed formula symbols including variable-index digits (§2, \
    pp. 917–918) and proves the pigeonhole tautology (§3, p. 918; §4 Lemmas 5–6 and Main \
    Theorem 7, pp. 923–925; Theorem 10, p. 926). Here we refute the unsatisfiable non-onto CNF \
    PHP^(n+1)_n (CNF.pigeonhole (n + 1) n: every row inhabited and every column containing at most \
    one true entry, allowing multiple true entries per row), encoded as Frege hypotheses via \
    Clause.toFormula (preserving semantics by Clause.eval_toFormula). The native Hilbert calculus \
    (Cslib.Logic.PL.Frege), bundled CNF hypotheses, hole-first invariant, balanced ripple-carry \
    adder tree (Frege.countBits with evaluation law Frege.lsbValue_map_countBits), and \
    quantitative Kalmar truth-table instantiation are the corresponding model and proof choices. \
    Lean's Frege.proofSize counts each atom as one AST node (Proposition.size); variable \
    coordinates add at most a logarithmic name-length factor, and the explicit unoptimized bound \
    Frege.proofSize L ≤ 2^92 * (n + 2)^20 is for AST node count. On the resolution side, Lean \
    measures clause lines (CNF.RefutableInSize) and imports \
    CNF.two_pow_le_of_refutableInSize_pigeonhole (2^⌊n/24⌋), which follows the Beame–Pitassi \
    (FOCS 1996, §2 and §3 Theorem 2, p. 276) bottleneck simplification with a different constant \
    and floor, retaining Haken (1985) as historical attribution. \
    not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole rules out any polynomially \
    bounded translation from Frege AST size to resolution line count on PHP^(n+1)_n; full \
    Cook–Reckhow p-simulation packaging with explicit bit encodings is not included here."
