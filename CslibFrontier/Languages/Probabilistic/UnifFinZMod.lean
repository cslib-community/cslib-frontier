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
import Mathlib.Data.ZMod.Basic

/-!
# Bridging `ProbComp.unifFin` to uniform distributions over `ZMod q`

Connects the closed probabilistic sampler `Fin.val <$> ProbComp.unifFin (q - 1)` to
`(PMF.uniformOfFintype (ZMod q)).map ZMod.val` for any `[NeZero q]`.

## Main results

* `Cslib.ProbComp.eval_map_unifFinVal`: law of `Fin.val <$> ProbComp.unifFin (q - 1)` as
  `(PMF.uniformOfFintype (ZMod q)).map ZMod.val`.
* `Cslib.ProbComp.eval_bind_unifFin_val`: bind form rewriting
  `(ProbComp.unifFin (q - 1)).eval.bind (fun a => f a.val)` to a bind over
  `PMF.uniformOfFintype (ZMod q)`.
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

/-- For `q ≠ 0`, binding a function of `Fin.val` over `(ProbComp.unifFin (q - 1)).eval` has the
exact same distribution as binding the same function of `ZMod.val` over
`PMF.uniformOfFintype (ZMod q)`. -/
theorem eval_bind_unifFin_val {α : Type*} (q : ℕ) [NeZero q] (f : ℕ → PMF α) :
    (unifFin (q - 1)).eval.bind (fun a => f a.val) =
      (PMF.uniformOfFintype (ZMod q)).bind (fun z => f z.val) := by
  simpa only [eval_map, PMF.bind_map, Function.comp_def] using
    congrArg (·.bind f) (eval_map_unifFinVal q)

end Cslib.ProbComp
