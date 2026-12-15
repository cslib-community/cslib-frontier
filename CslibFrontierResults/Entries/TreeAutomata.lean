/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Tree.Basic
import CslibFrontier.Computability.Automata.Tree.Ogden
import CslibFrontier.Computability.Automata.Tree.TopDown
import CslibFrontier.Computability.Automata.Tree.Homomorphism

/-!
# Collected results: Regular Tree Languages and Finite Tree Automata (Handbook 3.1)

Records the checked Lean references for regular tree languages over finite ranked alphabets
(Handbook of Formal Languages, Volume 3, Chapter 1 [GecsegSteinby1997]; *Tree Automata Techniques
and Applications* [ComonEtAl2008]): bottom-up determinization, Boolean closure, Myhill–Nerode,
Ogden's and pumping lemmas, top-down equivalence and deterministic weakness, homomorphism closure
and non-closure, and decidable emptiness.
-/

register_result "tree-automata-determinization" where
  title := "Powerset determinization and equivalence of deterministic and nondeterministic \
    bottom-up finite tree automata"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Theorem 1.1.9", locator := unverified },
    { paper := GecsegSteinby1997,
      theorem := "§5: subset construction for n.d.f. ΣX-recognizers (unnumbered)",
      locator := "Vol. 3, Ch. 1, §5, p. 12" },
    { paper := ThatcherWright1968, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Tree.NFTA.language_toDFTA,
    Cslib.Automata.Tree.isRegular_iff_exists_nfta
  ]
  scope := "Finite ranked alphabets RankedAlphabet.{u} and ground trees RTree A; computable \
    powerset determinization NFTA.toDFTA from bottom-up NFTA to complete bottom-up TreeAutomaton \
    preserving the recognized tree language."

register_result "tree-automata-boolean-closure" where
  title := "Closure of regular tree languages under Boolean operations"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Theorem 1.3.1", locator := unverified },
    { paper := GecsegSteinby1997, theorem := "Proposition 7.1",
      locator := "Vol. 3, Ch. 1, §7, p. 15" }
  ]
  theorems := [
    Cslib.Automata.Tree.IsRegular.compl,
    Cslib.Automata.Tree.IsRegular.inter,
    Cslib.Automata.Tree.IsRegular.union,
    Cslib.Automata.Tree.IsRegular.sdiff
  ]
  scope := "Regular tree languages IsRegular over arbitrary finite ranked alphabets \
    RankedAlphabet.{u}, proved via complement and product constructions on complete bottom-up \
    deterministic tree automata (together with empty and universal regular tree languages)."

register_result "tree-automata-myhill-nerode" where
  title := "Myhill–Nerode theorem for regular tree languages"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := unverified, locator := unverified },
    { paper := GecsegSteinby1997, theorem := "Proposition 11.2",
      locator := "Vol. 3, Ch. 1, §11, p. 25" }
  ]
  theorems := [
    Cslib.Automata.Tree.isRegular_iff_finite_nerodeQuotient
  ]
  scope := "A tree language L over a finite ranked alphabet RankedAlphabet.{u} is regular if and \
    only if the quotient of RTree A by the syntactic single-hole context congruence nerodeSetoid L \
    is finite."

register_result "tree-automata-ogden-and-pumping" where
  title := "Ogden's lemma and pumping lemma for regular tree languages"
  topic := "automata theory"
  sources := [
    { paper := Kuhlmann2008, theorem := unverified, locator := unverified },
    { paper := ComonEtAl2008, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Automata.Tree.IsRegular.ogden_strong,
    Cslib.Automata.Tree.IsRegular.ogden,
    Cslib.Automata.Tree.IsRegular.pumping
  ]
  scope := "Generalized synchronized m-context Ogden's lemma, single-context Ogden's lemma, and \
    classical size pumping lemma for regular tree languages over finite ranked alphabets \
    RankedAlphabet.{u}."

register_result "tree-automata-top-down" where
  title := "Equivalence of nondeterministic top-down and bottom-up tree automata and strict \
    weakness of deterministic top-down tree automata"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Theorem 1.6.1 and Proposition 1.6.2",
      locator := unverified },
    { paper := GecsegSteinby1997,
      theorem := "§5: n.d.r. and d.r. ΣX-recognizers, with the {f(x, y), f(y, x)} example \
        (unnumbered)",
      locator := "Vol. 3, Ch. 1, §5, pp. 12–13" }
  ]
  theorems := [
    Cslib.Automata.Tree.isRegular_iff_exists_topDownNFTA,
    Cslib.Automata.Tree.TopDownDFTA.isRegular,
    Cslib.Automata.Tree.exists_isRegular_not_topDownDFTA
  ]
  scope := "Nondeterministic top-down automata TopDownNFTA recognize exactly IsRegular over any \
    RankedAlphabet.{u}; single-initial-state deterministic top-down automata TopDownDFTA recognize \
    a strict subclass, separated by {f(a, b), f(b, a)}."

register_result "tree-automata-homomorphism-closure" where
  title := "Closure of regular tree languages under inverse and linear tree homomorphisms and \
    non-closure under non-linear tree homomorphisms"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := "Theorems 1.4.3 and 1.4.4", locator := unverified },
    { paper := GecsegSteinby1997,
      theorem := "Proposition 7.8 and the copying example before it",
      locator := "Vol. 3, Ch. 1, §7, pp. 18–19" }
  ]
  theorems := [
    Cslib.Automata.Tree.IsRegular.preimage_treeHom,
    Cslib.Automata.Tree.IsRegular.image_treeHom_of_isLinear,
    Cslib.Automata.Tree.exists_treeHom_isRegular_not_isRegular_image
  ]
  scope := "Arbitrary tree homomorphisms TreeHom A B preserve IsRegular under preimage; linear \
    tree homomorphisms (including erasing and variable-only maps) preserve IsRegular under direct \
    image; duplicating non-linear homomorphisms do not preserve IsRegular in general."

register_result "tree-automata-emptiness-decidable" where
  title := "Reachability characterization and decidability of emptiness, inclusion, and \
    equivalence for finite tree automata"
  topic := "automata theory"
  sources := [
    { paper := ComonEtAl2008, theorem := unverified, locator := unverified },
    { paper := GecsegSteinby1997, theorem := "Proposition 5.3 (emptiness and finiteness)",
      locator := "Vol. 3, Ch. 1, §5, p. 11" }
  ]
  theorems := [
    Cslib.Automata.Tree.TreeAutomaton.mem_reachableStates_iff,
    Cslib.Automata.Tree.TreeAutomaton.nonempty_language_iff
  ]
  scope := "Computable fixed-point reachable state set TreeAutomaton.reachableStates for any \
    bottom-up TreeAutomaton over RankedAlphabet.{u}, yielding Decidable instances for emptiness, \
    language inclusion, and language equivalence (without claiming a machine running-time bound)."
