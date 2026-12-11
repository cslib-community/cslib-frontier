/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TFNP.FactoringPPA
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Lonely

/-! # Involution (`Lonely`) PPA-completeness and factoring in `PPA` -/

register_result "lonely-ppa-characterization-and-completeness" where
  title := "Involution (Lonely) characterization of PPA and PPA-completeness of circuit Lonely"
  topic := "search problems"
  sources := [
    { paper := BeameEtAl1998,
      theorem := "Theorem 2 (equivalence of LEAF and LONELY formulations of PPA)",
      locator := "Author copy NPsearch.ps (UToronto, 29 pp., SHA-256 9692d6bb), Section 2.5 \
        printed pp. 7–9 (PDF pp. 8–10; Thm. 2 printed p. 8 / PDF p. 9, proof printed p. 9 / \
        PDF p. 10)" }
  ]
  theorems := [
    Cslib.Complexity.lonelyRel_searchReducible_leafRel,
    Cslib.Complexity.leafRel_searchReducible_lonelyRel,
    Cslib.Complexity.mem_PPA_iff_lonely,
    Cslib.Complexity.Lonely_mem_PPA,
    Cslib.Complexity.Lonely_searchComplete
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against BeameEtAl1998 https://www.cs.toronto.edu/~sacook/homepage/NPsearch.ps \
    (29 pp., SHA-256 9692d6bb, §2.5 printed pp. 7–9 / PDF pp. 8–10, Thm. 2 printed p. 8 / PDF \
    p. 9). Paywalled Papadimitriou1994PPAD moved out of sources as historical credit for \
    defining PPA. Verified lonelyRel, leafRel, PPA, SearchReducible, and all 5 registered \
    theorems."
  scope := "Proves mutual polynomial-time search reductions (SearchReducible) between the \
    degree-≤ 2 parity (leafRel) and positive-dimensional hypercube involution (lonelyRel) \
    formulations of PPA, yielding mem_PPA_iff_lonely, and establishes \
    SearchComplete @PPA encLonely Lonely for the circuit-presented involution problem Lonely \
    over (ℕ × CircuitCode) with unary bit-width offset k (bit-width k + 1 ≥ 1). Historical \
    credit for defining PPA: Papadimitriou (1994) (paywalled, not in sources)."

register_result "buresh-oppenheim-sqrt-neg-one-factoring-ppa" where
  title := "Square roots of -1 modulo N ≡ 1 (mod 4) or proper factoring in PPA"
  topic := "search problems"
  sources := [
    { paper := Jerabek2016,
      theorem := "Theorem 3.4, Definition 4.4, Lemma 4.5 (FacRoot_{-1} in PPA), and Example 4.6",
      locator := "arXiv:1207.5220v3 (28 Jul 2015, 24 pp., SHA-256 83df89e1), §1 p. 1, §3 Thm. \
        3.4 p. 8, and §4.2 Def. 4.4 / Lemma 4.5 / Ex. 4.6 p. 16" }
  ]
  theorems := [
    Cslib.Complexity.NontrivialFactorRel_searchReducible_SqCongruenceRel,
    Cslib.Complexity.SqrtNegOneOrFactor_mem_PPA,
    Cslib.Complexity.exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one,
    Cslib.Complexity.SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one,
    Cslib.Complexity.SqrtNegOneOrFactor_factor_of_blum
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against Jerabek2016 https://arxiv.org/pdf/1207.5220v3 (24 pp., SHA-256 83df89e1, \
    §1 p. 1, §3 Thm. 3.4 p. 8, §4.2 Def. 4.4, Lemma 4.5, Ex. 4.6 p. 16). Unpublished \
    BureshOppenheim2006 (UToronto URL 404) moved out of sources as historical credit (also cited \
    in Jerabek §1 p. 1 and §4.2 p. 16). Verified SqrtNegOneOrFactor, NontrivialFactorRel, \
    SqCongruenceRel, and all 5 theorems."
  scope := "Formalizes the deterministic a = -1, N ≡ 1 [MOD 4] special case of square-root or \
    factoring in PPA (Buresh-Oppenheim 2006; summarized in Jeřábek 2016): \
    SqrtNegOneOrFactor ∈ PPA encNat on binary natural numbers, forcing a proper factor whenever \
    -1 is a non-square in ZMod N (including Blum semiprimes N = p * q with p ≡ q ≡ 3 [MOD 4]) \
    and recovering a square root of -1 when N = p ≡ 1 [MOD 4] is prime, together with the Levin \
    reduction NontrivialFactorRel_searchReducible_SqCongruenceRel. General modular square-root \
    factoring in PPA for arbitrary odd N and Jacobi symbol (a / N) = 1 and randomized reductions \
    from general factoring are not formalized here."
