/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepModel
public import CslibFrontier.Computability.Complexity.Problems.STCON
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.NL
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness

/-!
# Directed `s`–`t` connectivity lies in catalytic logspace (`STCON ∈ CL`)

This module proves `Cslib.Complexity.STCON_mem_CL : STCON ∈ CL encSTCON`
[BuhrmanCleveKouckyLoffSpeelman2014] by combining `STCON ∈ NL encSTCON`
(`Cslib.Complexity.STCON.mem_NL`) with `NL ⊆ CL` (`Cslib.Complexity.NL_subset_CL`), which routes
through the generalized catalytic `ZMod (2 ^ m)` matrix-powering decider in
`CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering`.

## Main result

* `Cslib.Complexity.STCON_mem_CL`: **`STCON ∈ CL encSTCON`**.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep

/-- **`STCON ∈ CL`**: directed `s`–`t` connectivity is decided in deterministic catalytic
logarithmic space [BuhrmanCleveKouckyLoffSpeelman2014]. -/
theorem STCON_mem_CL : STCON ∈ CL encSTCON :=
  NL_subset_CL STCON.mem_NL

end Cslib.Complexity
