/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.NoPorts

/-! Tests for the no-ports dictionary bound, through an ordinary import: the site of a column. -/

public section

namespace CslibFrontierTests.VandermondeDictionaryNoPorts

open Cslib Cslib.Circuits

-- With `a = 3` slots per site, column `4` is the slot `1` of site `1`.
example : siteOf (d := 2) (a := 3) 4 = 1 := by decide

end CslibFrontierTests.VandermondeDictionaryNoPorts
