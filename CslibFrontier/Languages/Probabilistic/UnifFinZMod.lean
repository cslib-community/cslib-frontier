/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic

/-!
# Bridging `ProbComp.unifFin` to uniform distributions over `ZMod q`

Connects the closed probabilistic sampler `Fin.val <$> ProbComp.unifFin (q - 1)` to
`(PMF.uniformOfFintype (ZMod q)).map ZMod.val` for any `[NeZero q]`.

## Main results

* `Cslib.ProbComp.eval_map_unifFinVal`: law of `Fin.val <$> ProbComp.unifFin (q - 1)` as
  `(PMF.uniformOfFintype (ZMod q)).map ZMod.val`.
-/

public section

namespace Cslib.ProbComp

open Cslib.Probability

/-- For `q ≠ 0`, `Fin.val <$> ProbComp.unifFin (q - 1)` has the exact law of `ZMod.val` applied to
a uniform element of `ZMod q`. -/
theorem eval_map_unifFinVal (q : ℕ) [NeZero q] :
    ((Fin.val <$> unifFin (q - 1)) : ProbComp ℕ).eval =
      (PMF.uniformOfFintype (ZMod q)).map ZMod.val := by
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel (NeZero.pos q)
  let e : Fin (q - 1 + 1) ≃ ZMod q := (finCongr hq).trans (ZMod.finEquiv q).toEquiv
  have hmap : (PMF.uniformOfFintype (Fin (q - 1 + 1))).map e = PMF.uniformOfFintype (ZMod q) :=
    PMF.uniformOfFintype_map_equiv e
  have hfun : (ZMod.val ∘ e : Fin (q - 1 + 1) → ℕ) = Fin.val := by
    funext x
    cases q with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m => rfl
  rw [eval_map, eval_unifFin, ← hmap, PMF.map_comp, hfun]

end Cslib.ProbComp
