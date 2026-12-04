/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

import all CslibFrontier.Computability.PCP.ReedSolomonLeafCheck
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPReedSolomonLeafCheck

open Cslib Cslib.PCP

-- Eight points give one interpolation sample. Corrupting the last value must still be detected.
example :
    let points := BitString.enumList 3
    let word := points.map fun point => (point, [true, false, false])
    let corrupted := word.set 7 (points.getD 7 [], [false, false, false])
    points.length = 8 ∧ points.Nodup ∧
      reedSolomonLeafCheck (BinaryField.fieldTable 3) 3 word = true ∧
      reedSolomonLeafCheck (BinaryField.fieldTable 3) 3 corrupted = false := by
  decide +kernel

end CslibFrontierTests.PCPReedSolomonLeafCheck
