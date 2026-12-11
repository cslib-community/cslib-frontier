/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.SecondOrder.TreeMSO.ToRegular
import CslibFrontier.Logics.SecondOrder.TreeMSO.OfRegular

/-! # Collected results: Finite ranked-tree automata and MSO (Thatcher–Wright / Doner) -/

register_result "finite-tree-automata-mso" where
  title := "Thatcher–Wright / Doner: MSO-definable finite ranked-tree languages are the regular \
    tree languages"
  topic := "descriptive complexity"
  sources := [
    { paper := Thomas1997,
      theorem := "Theorem 3.6",
      locator := "Section 3.2, p. 402" }
  ]
  theorems := [
    Cslib.Logic.TreeMSO.definable_iff_isRegular,
    Cslib.Logic.TreeMSO.definable_of_isRegular
  ]
  corollaries := [
    Cslib.Logic.TreeMSO.Definable.isRegular,
    Cslib.Logic.TreeMSO.dftaSentence_language,
    Cslib.Logic.TreeMSO.Formula.isRegular_extLanguage
  ]
  review := .recorded
  scope := "Languages of finite ranked trees (Cslib.Automata.Tree.RTree A) over any finite ranked \
    alphabet A : RankedAlphabet. MSO over finite tree structures uses domain t.Pos (0-based \
    Dewey/Gorn addresses dom(t) ⊆ {0, ..., A.maxRank - 1}*), 0-based child relations S_k \
    (k : Fin A.maxRank; 0-based counterpart of Thomas's S_1, ..., S_k), symbol predicates P_f, \
    equality, and monadic set membership; the root predicate and tree prefix/ancestor order \
    (Formula.isPrefix) are derived formulas. Regularity is Cslib.Automata.Tree.IsRegular \
    (bottom-up DFTA, proved equivalent to bottom-up NFTA via isRegular_iff_exists_nfta). \
    Historical references ThatcherWright1968, Doner (1970), and ComonEtAl2008 were not checked \
    against primary text here; infinite trees and S2S are tracked separately."
