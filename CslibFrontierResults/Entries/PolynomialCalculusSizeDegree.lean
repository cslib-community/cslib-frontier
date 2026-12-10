/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SizeDegree

/-! # Collected results: the size–degree tradeoff of polynomial calculus -/

register_result "polynomial-calculus-size-degree" where
  title := "Impagliazzo–Pudlák–Sgall: size–degree tradeoff for polynomial calculus"
  topic := "proof complexity"
  sources := [
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Theorem 5.2 and Corollary 5.3",
      locator := "ECCC TR97-042 (preprint numbering), Section 5, pp. 9–10" },
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 2.3",
      locator := "J. ACM 71(6), Article 37, Section 2.2, p. 37:8 (author-hosted PDF)" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.IsProof.refutableInDegree_add_sqrt_log_size,
    Cslib.Logic.PL.PC.IsProof.refutableInDegree_of_card_mul_pow_lt,
    Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size,
    Cslib.Logic.PL.PC.isBigO_sq_sub_div_card_log_size
  ]
  review := .recorded
  reviewNote := "Not yet checked against the sources by a non-author. The authoring agent read \
    the listed pages."
  scope := "Polynomial calculus proofs PC.IsProof over a commutative ring (the sources use a \
    field), in the N variables of a finite type, with the Boolean axiom of every variable among \
    the inputs and all inputs of degree at most d₀. Size is PC.size, the sum over the proof lines \
    of the numbers of monomials. A refutation of size S gives one of degree at most \
    d₀ + 2⌊√(N ln S)⌋ + 2; if every refutation has degree at least D ≥ d₀ + 2, every refutation \
    has size at least exp((D - d₀ - 2)² / (4N)); along families with D - d₀ → ∞, \
    (D - d₀)² / N = O(ln S). The source states Theorem 5.2 with O(d + √(n log M)) and \
    Corollary 5.3 for constant input degree; the finite form counting distinct monomials with at \
    least b variables is refutableInDegree_of_card_mul_pow_lt. PCR is the instance on the \
    literal variables, with N twice the number of original variables; no separate PCR \
    declaration is stated. The asymptotic form bounds the size of refutations from below; it does \
    not assert that refutations exist."

register_result "polynomial-calculus-restriction-multilinearization" where
  title := "Combining restrictions and multilinearizing in polynomial calculus"
  topic := "proof complexity"
  sources := [
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Lemma 3.1 and Lemma 5.1",
      locator := "ECCC TR97-042 (preprint numbering), p. 7 and p. 9" },
    { paper := CleggEdmondsImpagliazzo1996, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update,
    Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed pages of the preprint; it did not read Clegg–Edmonds–Impagliazzo, which the \
    preprint credits for Lemma 5.1."
  scope := "Over a commutative ring. Lemma 5.1: with the Boolean axiom of x among the inputs and \
    inputs of degree at most d, refutations of the restrictions x := 0 in degree d and x := 1 in \
    degree d + 1 give a refutation in degree d + 1. Lemma 3.1 is stated with b + 1 for the \
    source's b: if every monomial of every line has fewer than b distinct variables, a line of \
    degree at most d has a derivation of degree at most max b d, when the inputs have degree at \
    most d and the Boolean axioms of the variables occurring in the lines are inputs."
