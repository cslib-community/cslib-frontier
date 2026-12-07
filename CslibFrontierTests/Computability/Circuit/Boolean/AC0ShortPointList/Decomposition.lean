/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition

public section

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.Decomposition

open Cslib.Circuits.Boolean.AC0ShortPointList

example : widthClosure 1 (∅ : Finset (BitString 2)) = ∅ := by
  rfl

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.Decomposition
