/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.LosslessModes

/-! # Characteristic polynomials of two lossless networks

* `tank`: a `1 H` inductor and a `1 F` capacitor in parallel; `χ (0) = -1`, `χ (1) = -2`
  (`χ = -(1 + s²)`, computed by hand), so `χ ≠ 0` and its roots lie on the imaginary axis
  (`tank_modes`).
* `loop`: two `1 H` inductors in parallel (an inductor-only loop); `χ (0) = 0`, `χ (1) = 2`
  (`χ = 2 s` by hand: odd, of degree `1`), so it has the natural frequency `0`, a circulating DC
  current (`loop_mode_zero`). "An LC network has even order" is false.
-/

open Polynomial Cslib.Electrical

set_option linter.privateModule false

namespace CslibFrontierTests.LosslessModes

/-- A parallel L–C tank between node 1 and the ground. -/
def tank : Netlist := ⟨1, 0, [⟨1, 0, .inductor 1⟩, ⟨1, 0, .capacitor 1⟩]⟩

/-- Two inductors in parallel between node 1 and the ground. -/
def loop : Netlist := ⟨1, 0, [⟨1, 0, .inductor 1⟩, ⟨1, 0, .inductor 1⟩]⟩

/-- `χ (t)` as the determinant of the rational matrix `t E - F`. -/
private theorem eval_charPoly (c : Netlist) (t : ℚ) :
    c.charPoly.eval t =
      (Matrix.of fun r j : Fin c.size => t * c.eEntry r j - c.fEntry r j).det := by
  rw [Netlist.charPoly, ← coe_evalRingHom, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun r j => ?_)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Netlist.pencil, coe_evalRingHom,
    eval_sub, eval_mul, eval_C, eval_X, Matrix.of_apply]
  ring

theorem tank_eval : tank.charPoly.eval 0 = -1 ∧ tank.charPoly.eval 1 = -2 := by
  rw [eval_charPoly, eval_charPoly]
  constructor <;> erw [Matrix.det_fin_three] <;> decide +kernel

theorem loop_eval : loop.charPoly.eval 0 = 0 ∧ loop.charPoly.eval 1 = 2 := by
  rw [eval_charPoly, eval_charPoly]
  constructor <;> erw [Matrix.det_fin_three] <;> decide +kernel

/-- The tank's natural frequencies are on the imaginary axis (they are `± i`). -/
theorem tank_modes {s : ℂ} (hs : aeval s tank.charPoly = 0) : s.re = 0 :=
  Netlist.re_eq_zero_of_aeval_charPoly (by decide) (fun h => by
    have := tank_eval.1; rw [h] at this; simp at this) hs

/-- The inductor loop has a natural frequency at `0`, and its characteristic polynomial is not
zero; by `Netlist.rootMultiplicity_zero_mod_two` its degree is odd exactly when that mode has odd
multiplicity. -/
theorem loop_mode_zero : loop.charPoly.IsRoot 0 ∧ loop.charPoly ≠ 0 :=
  ⟨loop_eval.1, fun h => by have := loop_eval.2; rw [h] at this; simp at this⟩

end CslibFrontierTests.LosslessModes
