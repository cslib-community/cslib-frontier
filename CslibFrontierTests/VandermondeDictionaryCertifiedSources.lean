/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.CertifiedSources

/-! Tests for the certified no-ports dictionary sources, through an ordinary import: the bound, and
the sets of sites of the labels, which are the images of their columns under `siteOf`. -/

namespace CslibFrontierTests.VandermondeDictionaryCertifiedSources

open Cslib Cslib.Circuits

-- The certified sources give the no-ports dictionary bound.
example {K : Type} [Field K] (S : CertifiedDictionarySources K) : NoPortsDictionaryBound K :=
  noPortsDictionaryBound_of_certifiedDictionarySources S

-- Two columns of one site give a single site: the site set can be smaller than the label.
example : (({0, 1} : Finset (Fin (3 * 2))).image siteOf) = {0} := by decide

-- The last column of the last site.
example : siteOf (d := 3) (a := 2) 5 = 2 := by decide

-- Columns at every site give every site.
example : (({0, 2, 4} : Finset (Fin (3 * 2))).image siteOf) = Finset.univ := by decide

end CslibFrontierTests.VandermondeDictionaryCertifiedSources
