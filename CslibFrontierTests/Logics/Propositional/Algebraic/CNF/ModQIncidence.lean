/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.ModQIncidence
public import Mathlib.Data.Sym.Sym2

/-!
# Tests for `ModQIncidence`

Concrete sanity checks for `Cslib.Logic.PL.modQIncSign`, `Cslib.Logic.PL.modQEndpointPair`,
and `Cslib.Logic.PL.zPow` on small multigraphs and roots of unity.
-/

public section

namespace CslibFrontierTests.ModQIncidence

open Cslib Cslib.Logic.PL

/-- Two-edge test multigraph on `Fin 3` with one regular edge `0 — 1` and one loop at `2`. -/
def sampleEnds : Fin 2 → Sym2 (Fin 3)
  | 0 => s((0 : Fin 3), 1)
  | 1 => s((2 : Fin 3), 2)

example : modQIncSign 3 sampleEnds 2 1 = 0 := by
  refine modQIncSign_eq_zero_of_isDiag 3 2 ?_
  simp [sampleEnds]

example : modQIncSign 3 sampleEnds 2 0 = 0 := by
  refine modQIncSign_eq_zero_of_notMem 3 ?_
  simp [sampleEnds]

example : modQIncSign 3 sampleEnds 0 0 ≠ 0 := by
  rw [modQIncSign_ne_zero_iff (by omega) sampleEnds 0 0, Multigraph.mem_incidence]
  refine ⟨?_, ?_⟩ <;> simp [sampleEnds]

example : modQIncSign 3 sampleEnds 1 0 = -modQIncSign 3 sampleEnds 0 0 := by
  refine modQIncSign_other_eq_neg 3 (by decide) ?_ ?_ <;> simp [sampleEnds]

example : modQIncSign 3 sampleEnds 0 0 = 1 ∨ modQIncSign 3 sampleEnds 0 0 = -1 := by
  refine modQIncSign_eq_one_or_neg_one_of_mem 3 ?_ ?_ <;> simp [sampleEnds]

example : ∑ v : Fin 3, modQIncSign 3 sampleEnds v 0 = 0 :=
  sum_modQIncSign_eq_zero 3 sampleEnds 0

example (u : Fin 3 → ZMod 3) :
    ∑ v : Fin 3, modQIncSign 3 sampleEnds v 0 * u v =
      u (modQEndpointPair sampleEnds 0).1 - u (modQEndpointPair sampleEnds 0).2 := by
  rw [sum_modQIncSign_mul]
  simp [sampleEnds]

example : zPow (2 : ZMod 7) (0 : ZMod 3) = 1 := rfl

example : zPow (2 : ZMod 7) ((1 : ZMod 3) + 2) =
    zPow (2 : ZMod 7) (1 : ZMod 3) * zPow (2 : ZMod 7) (2 : ZMod 3) := by
  exact zPow_add (q := 3) (by omega) (ω := (2 : ZMod 7)) (by decide) 1 2

example : zPow (2 : ZMod 7) (∑ _i : Fin 3, (1 : ZMod 3)) =
    ∏ _i : Fin 3, zPow (2 : ZMod 7) (1 : ZMod 3) := by
  exact zPow_sum (q := 3) (by omega) (ω := (2 : ZMod 7)) (by decide) Finset.univ _

end CslibFrontierTests.ModQIncidence
