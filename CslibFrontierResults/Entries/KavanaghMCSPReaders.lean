/-
Copyright (c) 2027 James W. E. Kavanagh, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James W. E. Kavanagh, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.MultiPartition.Collision
import CslibFrontier.Computability.Circuit.NNF.Collision
import CslibFrontier.Computability.BranchingProgram.ReadOnceCollision

/-!
# Collected results: collisions of separated words in DNNFs and read-once programs
-/

register_result "kavanagh-collision-lemma" where
  title := "Kavanagh: a separated family whose same-class hybrids stay in A has |X|^2 ≤ 882 w |A|"
  topic := "meta-complexity"
  sources := [
    { paper := Kavanagh2026Readers, theorem := "Lemma 2.1",
      locator := "Section 2 (Readers.tex, lemma label charge), verification package commit \
        d91e755a9035025c6e59170a80fc57663a7dd5cd" }
  ]
  theorems := [
    Cslib.Communication.MultiPartition.sq_card_le_of_forall_piecewise_mem,
    Cslib.Communication.MultiPartition.sq_card_le_of_isBalancedRectangle
  ]
  scope := "Words on a nonempty finite set of D positions; separation is 64 |D - 2 d(x, y)| ≤ D \
    for distinct members (correlation at most 1/64). The first theorem is the lemma for an \
    assignment to classes with cuts leaving at least D/4 positions on each side; membership of \
    the family in A is derived from the hybrid condition. The second is its 'in particular' \
    clause, for balanced rectangles in the library's sense (a third on each side, stronger than \
    the quarter needed) that lie in A and contain the family."

register_result "kavanagh-dnnf-collision" where
  title := "Kavanagh: a DNNF with s nodes accepting A and a separated family X has \
    |X|^2 ≤ 882 s |A|"
  topic := "meta-complexity"
  sources := [
    { paper := Kavanagh2026Readers, theorem := "Lemmas 2.1 and 2.2",
      locator := "Section 2 (Readers.tex, lemma labels charge and descent), verification package \
        commit d91e755a9035025c6e59170a80fc57663a7dd5cd" }
  ]
  theorems := [Cslib.Circuits.NNF.sq_card_le_of_isDecomposable]
  scope := "DNNFs of the library (literal and constant leaves, binary AND with disjoint supports, \
    binary OR, size the number of nodes), on at least two variables. The source composes its \
    Lemma 2.2 descent, which assumes D ≥ 8 and at most 2^floor(D/4) accepted words, with Lemma \
    2.1; here the balanced rectangle cover of Bova, Capelli, Mengel and Slivovsky \
    (NNF.exists_isCover) replaces the descent and needs neither hypothesis. This is a step of the \
    source's main theorem; the MCSP bounds are not covered."

register_result "kavanagh-read-once-collision" where
  title := "Kavanagh: a sparse read-once NBP with n nodes accepting A and a separated family X has \
    |X|^2 ≤ 882 n |A|"
  topic := "meta-complexity"
  sources := [
    { paper := Kavanagh2026Readers, theorem := "Lemmas 2.1 and 2.2",
      locator := "Section 2 (Readers.tex, lemma labels charge and descent), verification package \
        commit d91e755a9035025c6e59170a80fc57663a7dd5cd" }
  ]
  theorems := [Cslib.BranchingPrograms.NBP.sq_card_le_of_isReadOnce]
  scope := "Syntactically read-once nondeterministic branching programs of the library (NBP with \
    NBP.IsReadOnce over Bool: no variable tested twice on any source-to-target path), counting \
    all nodes, with any number of wires at a node, on D ≥ 3 variables and accepting at most \
    2^floor(D/4) words. The source's programs have exits, binary guesses and binary queries and \
    count all vertices; each gives an NBP with at most one more node (this translation is not \
    formalized). \
    The source assumes D ≥ 8. This is a step of the source's main theorem; the MCSP bounds are \
    not covered."
