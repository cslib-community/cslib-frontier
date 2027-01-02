/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.SecondOrder.Arity

/-! # Ajtai (1983): parity of a relation needs relation variables of at least the same arity -/

register_result "ajtai-parity-arity" where
  title := "Ajtai: parity of a (k+1)-ary relation is not definable in existential second-order \
    logic with relation variables of arity at most k"
  topic := "descriptive complexity"
  sources := [
    { paper := Ajtai1983,
      theorem := "Theorem 2.1(A), negative half",
      locator := "p. 14; definition of \"weakly Σ¹_{i,j}\" on p. 4, quantifiers on p. 3" },
    { paper := Fagin1993,
      theorem := "Theorem 7.5",
      locator := "§7, p. 25; definition of the classes F_m(S) on p. 24" },
    { paper := Libkin2004,
      theorem := "Exercise 9.13(b)",
      locator := "Author full PDF (fmt.pdf, 2012 printing), p. 176" }
  ]
  theorems := [
    Cslib.Logic.ESO.eventually_forall_exists_not_realize_iff_card_modEq,
    Cslib.Logic.ESO.not_forall_realize_iff_even_card
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI source check by ajtai-source-check (Claude Opus \
    5.6, 2027-01-02, commit 14e3f2ff37dd, \
    https://github.com/cslib-community/cslib-frontier/pull/26275#issuecomment-8308183171; not \
    human review) against Ajtai1983 pp. 3, 4, 13, 14 and 16 (journal scan), Fagin1993 pp. 5, 24 \
    and 25 (journal scan) and Libkin2004 p. 176 (author's PDF, \
    https://homepages.inf.ed.ac.uk/libkin/fmt/fmt.pdf). Ajtai's proofs were not checked."
  scope := "Unconditional. P is a relation symbol of arity k + 1 in an arbitrary language L, and \
    Φ is an existential second-order sentence of L (ESO.Sentence) whose relation variables have \
    arity at most k. The first theorem is the negative half of Ajtai's Theorem 2.1(A): for all \
    large n and every structure N on n elements, some change of the interpretation of P in N \
    gives a structure on which Φ is wrong about |P| ≡ b (mod 2). Ajtai takes a k-ary P with k > 1 \
    and says 'not weakly Σ¹_{1,k−1} or Π¹_{1,k−1}', so his k is k + 1 here. This means that no \
    sentence is right for infinitely many interpretations of the other symbols. Both forms are \
    the same, because a sentence has finitely many symbols and these have finitely many \
    interpretations on n elements. The case b = 1 is the Π¹₁ statement, since a universal \
    sentence is the negation of an existential one. Differences from Theorem 2.1: his relation \
    variables have arity exactly k ≥ 1 in the notation used here; here the arity is at most k, \
    and unary P (k = 0) is included (for first-order sentences this case follows from Ajtai's \
    Theorem 1.2′, p. 13). The positive half (|P| even is Δ¹₁ with variables of arity k + 1 for k \
    ≥ 1) is not formalized. The second theorem is the form of Fagin1993 and Libkin2004 over all \
    finite structures, also when only structures with at least n₀ elements count. Tuples are \
    ordered tuples. Arity 0 for P is excluded because the claim is false there (checked example \
    in the module). The proof follows Ajtai's plan, but it uses a circuit bound, which comes from \
    the library's Håstad-Tal Fourier tail bound \
    (hastad-tal-multi-switching-fourier-tail-and-fooling), through the statement that a \
    constant-depth circuit of polynomial size for the parity of m bits needs m / polylog(m) \
    nondeterministic bits (Cslib.Circuits.Boolean.Unbounded.lt_of_existsGuess_eq_parity)."
