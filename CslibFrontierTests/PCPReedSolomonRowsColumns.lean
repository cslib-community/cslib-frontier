/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

import CslibFrontier.Computability.PCP.ReedSolomonRowsColumns
import Mathlib.Data.ZMod.Basic

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPReedSolomonRowsColumns

open Cslib.PCP Polynomial
open scoped Polynomial.Bivariate

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- One inconsistent row gives seven disagreements on a 7-by-11 grid. -/
example :
    let A : Finset (ZMod 11) := {0, 1, 2, 3, 4, 5, 6}
    let B : Finset (ZMod 11) := Finset.univ
    let rows (y : ZMod 11) : (ZMod 11)[X] := C (if y = 0 then 1 else 0)
    ∃ Q : (ZMod 11)[X][Y], (∀ j, (Q.coeff j).degree < 1) ∧ Q.degree < 1 ∧
      8 ≤ (B.filter fun y => Q.eval (C y) = rows y).card ∧
      5 ≤ (A.filter fun x => Q.map (evalRingHom x) = 0).card := by
  intro A B rows
  have hbad : ((A ×ˢ B).filter fun z =>
      (rows z.2).eval z.1 ≠ (0 : (ZMod 11)[X]).eval z.2).card = 7 := by
    have hfilter : (A ×ˢ B).filter (fun z =>
        (rows z.2).eval z.1 ≠ (0 : (ZMod 11)[X]).eval z.2) =
        (A ×ˢ B).filter (fun z => z.2 = 0) := by
      refine Finset.filter_congr fun z _ => ?_
      by_cases h : z.2 = 0 <;> simp [rows, h]
    rw [hfilter]
    decide
  exact exists_bivariate_agree_on_grid_slices A B rows (fun _ => 0)
    (eX := 3) (eY := 4) (a := 1) (b := 1) (by decide) (by decide)
    (fun _ _ => degree_C_lt) (fun _ _ => by simp) (by decide) (hbad.trans_lt (by decide))

end CslibFrontierTests.PCPReedSolomonRowsColumns
