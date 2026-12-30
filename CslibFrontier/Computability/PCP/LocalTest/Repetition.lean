/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest

/-!
# Independent repetition of local tests

Re-exports independent `k`-fold repetition of local tests (`Cslib.PCP.LocalTest.repeatAll`,
`Cslib.PCP.LocalTest.passes_repeatAll`, `Cslib.PCP.LocalTest.acceptProb_repeatAll`) from
`CslibFrontier/Foundations/Data/LocalTest.lean` via `CslibFrontier/Computability/PCP/LocalTest.lean`
so existing PCP and property-testing importers continue to resolve all declarations unchanged.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* Directly imports `CslibFrontier/Computability/PCP/LocalTest.lean` (Bolton Bailey, Samuel
  Schlesinger), which re-exports `CslibFrontier/Foundations/Data/LocalTest.lean` (Bolton Bailey,
  Samuel Schlesinger).
-/
