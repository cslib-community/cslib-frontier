/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.DisjointUnion
import CslibFrontier.Logics.FirstOrder.Locality.NormalForm

/-!
# Collected results: Gaifman's normal form and games on disjoint unions
-/

register_result "gaifman-normal-form" where
  title := "Gaifman's normal form: first-order formulas are equivalent to Boolean combinations of \
    local formulas and basic local sentences"
  topic := "descriptive complexity"
  sources := [
    { paper := Gaifman1982,
      theorem := "Main Theorem, with the bounds on r, s and t",
      locator := "§1, pp. 109–110 (local formulas are defined on p. 108)" },
    { paper := Libkin2004,
      theorem := "Theorem 4.22, without the effectiveness of the transformation",
      locator := "§4.5, printed p. 60 / PDF p. 72" }
  ]
  theorems := [
    Cslib.Logic.FO.Locality.exists_gaifmanNormalForm,
    Cslib.Logic.FO.Locality.exists_gaifmanNormalForm_sentence
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI source check by gaifman-source-check (Claude Opus \
    5.6, 2027-01-02, commit 7132f27f7209, \
    https://github.com/cslib-community/cslib-frontier/pull/26495#issuecomment-8313437566; not \
    human review) against Gaifman1982 pp. 105-123 (published version, SHA-256 42163b0f) and \
    Libkin2004 pp. 59-65 (author's PDF, SHA-256 dac2cdd4)."
  scope := "Let φ have quantifier rank n and k free variables, over a relational vocabulary with \
    finitely many symbols. φ is equivalent, in all structures of a universe level, finite or \
    infinite, to a Boolean combination of formulas whose quantifiers range over the ball of \
    radius (7^n - 1)/2 around the free variables and of basic local sentences with radius at most \
    7^(n - 1) and at most n + k points. A sentence is equivalent, in all nonempty structures, to a \
    Boolean combination of basic local sentences of radius at most 7^(n - 1) with at most \
    max(n, 1) points. The bounds are those of Gaifman1982, where n is the quantifier depth; the \
    radii are smaller than the bound 7^n of Libkin2004. Differences: relation symbols may have \
    arity 0, which is why the theorem for sentences assumes a nonempty structure and allows one \
    point for n = 0. Both sources state that the transformation is effective. That is not proved \
    here: the normal form is obtained by selecting the types that occur in some structure. The \
    theorem gives a normal form for each universe level. By the Löwenheim–Skolem theorem one \
    normal form serves all levels; this is not stated. Gaifman1982 notes that infinitely many \
    relation symbols can be allowed by restricting to those of the formula; this reduction is not \
    stated in Lean. The proof plays Ehrenfeucht–Fraïssé games; Gaifman1982 eliminates quantifiers \
    and outlines a game proof without bounds (pp. 117–118). The radius is not optimal: \
    KeislerLotfallah2004 prove the theorem for sentences with radius 4^(n - 1). Gaifman1982 gives \
    a lower bound of 2^(n - 2) (p. 117) and a sharper form of the upper bounds (p. 115); neither \
    is stated here."

register_result "ehrenfeucht-fraisse-disjoint-union" where
  title := "Composition of Ehrenfeucht–Fraïssé games for disjoint unions"
  topic := "descriptive complexity"
  sources := [
    { paper := Libkin2004,
      theorem := "Exercise 3.15, second item (disjoint unions)",
      locator := "Chapter 3 exercises, printed pp. 42–43 / PDF pp. 54–55" }
  ]
  theorems := [
    Cslib.Logic.FO.DuplicatorWins.disjointUnion
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI source check by gaifman-source-check (Claude Opus \
    5.6, 2027-01-02, commit 7132f27f7209, \
    https://github.com/cslib-community/cslib-frontier/pull/26495#issuecomment-8313437566; not \
    human review) against Libkin2004 pp. 42-47 (author's PDF, SHA-256 dac2cdd4)."
  scope := "If Duplicator wins the n-round game on A₁, B₁ and on A₂, B₂, then she wins it on the \
    disjoint unions A of A₁, A₂ and B of B₁, B₂, from every position that combines positions of \
    the two games; the exercise is the case without pebbles. A disjoint union is given by two \
    embeddings with complementary images such that each tuple in a relation lies in one image. \
    Structures may be infinite and the vocabulary may be infinite. Embeddings preserve relations \
    of arity 0, so these have the same value in A, A₁ and A₂. If the vocabulary has a constant \
    symbol, no structure is a disjoint union in this sense. For arity 0, Libkin's definition of \
    the union of relations would take the disjunction. The first item of the exercise, Cartesian \
    products, is not covered."
