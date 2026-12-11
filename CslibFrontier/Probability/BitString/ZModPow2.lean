/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Probability.BitString
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.ZModPow2
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniformity of fixed-width bit encodings on `ZMod (2 ^ m)`

Bridges `PMF.uniformOfFintype (ZMod (2 ^ m))` and `Cslib.BitString.uniformList m` along
`Cslib.BitString.lowBits m ∘ ZMod.val`.

## Main results

* `Cslib.BitString.uniformOfFintype_map_lowBits`: encoding a uniform `ZMod (2 ^ m)` element via
  `lowBits m` gives `uniformList m`.
-/

public section

namespace Cslib.BitString

open Cslib.Probability

/-- Encoding a uniform `ZMod (2 ^ m)` element via `lowBits m` yields a uniform `m`-bit word. -/
theorem uniformOfFintype_map_lowBits (m : ℕ) :
    (PMF.uniformOfFintype (ZMod (2 ^ m))).map (fun x => lowBits m x.val) = uniformList m := by
  rw [uniformList]
  relabel_uniform (equivZModPow2 m).symm with x
  exact lowBits_eq_ofFn_equivFin_symm m ⟨x.val, x.val_lt⟩

end Cslib.BitString
