/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Degree
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.SizeDegree

/-! # Collected results: polynomial calculus lower bounds for the functional pigeonhole
principle -/

register_result "polynomial-calculus-functional-pigeonhole-degree" where
  title := "Razborov: polynomial calculus degree lower bound for the functional pigeonhole \
    principle"
  topic := "proof complexity"
  sources := [
    { paper := Razborov1998,
      theorem := "Theorem 3.1",
      locator := "Comput. Complex. 7, Definition 2.4 (p. 296) and Theorem 3.1 (p. 297), \
        author-hosted PostScript" },
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Theorem 2.9",
      locator := "ECCC TR97-042 (preprint numbering), Section 2, pp. 2–6" }
  ]
  theorems := [
    Cslib.Logic.PL.Algebraic.le_of_pc_refutableInDegree_algFPHP
  ]
  review := .recorded
  reviewNote := "Not yet checked against the sources by a non-author. The authoring agent read \
    the listed pages; it read the statements of Razborov's Definition 2.4 and Theorem 3.1, not \
    his proof. The formal proof follows Section 2 of the preprint."
  scope := "Polynomial calculus proofs PC.IsProof from algFPHP m n R: the pigeon equations \
    1 - Σⱼ x_ij, the products of two variables sharing a pigeon or a hole, and the Boolean axioms. \
    Over every nontrivial commutative ring (the sources use a field), with n ≥ 1 holes and any \
    number m of pigeons, every refutation has degree at least ⌈n/2⌉ + 1. For m ≤ n there is no \
    refutation at all, so the content is the case n < m."

register_result "polynomial-calculus-functional-pigeonhole-size" where
  title := "Impagliazzo–Pudlák–Sgall: polynomial calculus size lower bound for the functional \
    pigeonhole principle"
  topic := "proof complexity"
  sources := [
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Theorem 5.6 and Corollary 5.7",
      locator := "ECCC TR97-042 (preprint numbering), Section 5, p. 11" }
  ]
  theorems := [
    Cslib.Logic.PL.Algebraic.pc_refutableInDegree_algFPHP_sqrt_log_size,
    Cslib.Logic.PL.Algebraic.exp_sq_div_le_size_of_isProof_algFPHP,
    Cslib.Logic.PL.Algebraic.isBigO_natCast_log_size_of_isProof_algFPHP
  ]
  review := .recorded
  reviewNote := "Not yet checked against the source by a non-author. The authoring agent read \
    the listed page of the preprint."
  scope := "Polynomial calculus proofs PC.IsProof from algFPHP m n R, on the m n original \
    variables, without PCR twin variables. Size is PC.size, the sum over the proof lines of the \
    numbers of monomials. Over every commutative ring (the source uses a field), a refutation of \
    size S gives one of degree at most 2⌊√(2n ln S)⌋ + 2. Over every nontrivial commutative \
    ring, with n ≥ 2 holes and any number m of pigeons, every refutation has size at least \
    exp((n - 2)² / (32n)), and along families with n → ∞, n = O(ln S). The source states \
    Theorem 5.6 with O(√(n log M)) and Corollary 5.7 as 2^Ω(n) monomials. The asymptotic form \
    bounds the size of refutations from below; it does not assert that refutations exist."
