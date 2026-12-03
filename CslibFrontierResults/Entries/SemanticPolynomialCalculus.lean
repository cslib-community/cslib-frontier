/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.BitPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PseudoReduction
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Semantic

/-! # Collected results: semantic polynomial calculus and pseudo-reduction operators -/

register_result "semantic-polynomial-calculus-bit-pigeonhole-degree" where
  title := "Alekseev et al.: semantic polynomial calculus degree lower bound for the bit \
    pigeonhole principle"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Theorem 3.7",
      locator := "ECCC TR26-316, Definition 3.1 (p. 20), Theorem 3.7 (p. 22), Appendix A \
        (pp. 70–71)" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed pages. The source is a preprint that is not peer reviewed."
  scope := "Semantic polynomial calculus over ZMod 2, SemanticPC.RefutableInDegree: finitely many \
    lines, each a function on the cube of degree at most d, every line an axiom, the zero \
    function, or vanishing wherever two earlier lines vanish, and some line without zeros. The \
    axioms are the clause polynomials of CNF.bitPigeonhole m ℓ as functions on the cube. For \
    every ℓ ≥ 5, with n = 2^ℓ, and every number m of pigeons, a refutation of degree at most d \
    has n < 6d, so there is none of degree at most n/6. The source states this for all \
    sufficiently large n and every m > n; for m ≤ n the formula is satisfiable. Below the \
    threshold, the conclusion would be false at ℓ = 0 with m ≥ 2 (the empty clause), would only \
    say d ≠ 0 at ℓ = 1, 2, and is not settled here at ℓ = 3, 4. The clauses of an unordered pair \
    of pigeons occur once, while the source lists both orders. The proof substitutes into the \
    formal polynomial calculus instead of using the source's pigeon degree."

register_result "semantic-polynomial-calculus-simulation" where
  title := "Polynomial calculus simulates semantic polynomial calculus over F₂ with three times \
    the degree"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Lemma 2.1",
      locator := "ECCC TR26-316, Section 2.2 (pp. 16–17); the report credits the case p = 2 \
        and k = 2 of Lemma 15 of its reference [19]" }
  ]
  theorems := [
    Cslib.Logic.PL.SemanticPC.exists_eq_mul_add_mul,
    Cslib.Logic.PL.SemanticPC.mem_cubeDerivable_of_semantic,
    Cslib.Logic.PL.SemanticPC.RefutableInDegree.one_mem_cubeDerivable
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed pages. The source is a preprint that is not peer reviewed; its reference [19] was \
    not read."
  scope := "Functions on the cube {0,1}^V over ZMod 2, for an arbitrary type V of variables, with \
    degree that of BitString.lowDegree. If g vanishes wherever f₁ and f₂ do and f₂, g have degree \
    at most d, then g = h₁f₁ + h₂f₂ with h₁, h₂ of degree at most 2d (the degree of f₁ is not \
    used). If moreover f₁ has degree at most d and f₁, f₂ are derivable in degree 3d, so is g, in \
    PC.cubeDerivable, polynomial calculus in the Boolean quotient. A semantic refutation of degree \
    at most d gives a refutation of degree at most 3d there."

register_result "pseudo-reduction-lemma" where
  title := "Pseudo-reduction operators: the degree lower bound lemma and its completeness"
  topic := "proof complexity"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Lemma 4.2 and Proposition 4.3",
      locator := "ECCC TR26-316, Definition 4.1, Lemma 4.2 and Proposition 4.3 (pp. 25–26)" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.IsPseudoReduction.map_eq_zero_of_mem_cubeDerivable,
    Cslib.Logic.PL.PC.IsPseudoReduction.one_notMem_cubeDerivable,
    Cslib.Logic.PL.PC.isPseudoReduction_mkQ
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed pages. The source is a preprint that is not peer reviewed."
  scope := "Without background axioms (the case of a nonempty set of them, which the source \
    allows, is not covered): the domain is the functions on the cube of degree at most k, over an \
    arbitrary commutative ring and into an arbitrary module (the source works over F₂). \
    PC.cubeDerivable F k, the least submodule containing the axioms of degree at \
    most k and closed under multiplication by a variable within degree k, formalizes the source's \
    D_k(F). A pseudo-reduction operator vanishes on it; a nonzero one (positive rank over a \
    field) rules out the constant 1; and the quotient map by it is a pseudo-reduction operator, \
    whose kernel it is by Submodule.ker_mkQ."
