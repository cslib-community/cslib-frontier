/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.L2P.HistreeOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Tests for `L2P.HistreeOrder`

Concrete witnesses exercising `IsStrictLinearOrder`, `exists_unique_min_of_isStrictLinearOrder`,
`leafRankLt`, `isStrictLinearOrder_leafRankLt`, `isStrictLinearOrder_twoTreeOrderLt`,
`twoTreeExtract_min_spec`, `computableInPolyTime_twoTreeOrderLt`, and
`computableInPolyTime_twoTreeExtract`.
-/

namespace CslibFrontierTests.L2PHistreeOrder

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Concrete `leafRankLt` witnesses at `N = 2` (`tb = true`, honest word `[true, false]` is minimal)
and `IsStrictLinearOrder` on `BitString 2`. -/
example :
    leafRankLt 2 true [true, false] [false, false] = true ∧
    leafRankLt 2 true [false, false] [true, false] = false ∧
    leafRankLt 2 true [false, false] [false, true] = true ∧
    leafRankLt 2 true [true, false] [true, false] = false ∧
    IsStrictLinearOrder
      (fun x y : BitString 2 => leafRankLt 2 true (List.ofFn x) (List.ofFn y)) :=
  ⟨by decide, by decide, by decide, by decide, isStrictLinearOrder_leafRankLt 2 true⟩

/-- Concrete two-tree linear-order range-avoidance witness on the doubling map `C x := x ++ x`
(`N = 1`): `twoTreeOrderLt C 1` is a strict linear order with a unique minimum `w*` whose extracted
output `y* := twoTreeExtract C 1 (List.ofFn w*)` is a 2-bit non-image (`y* ≠ [false, false]`,
`y* ≠ [true, true]`), and both `twoTreeOrderLt` and `twoTreeExtract` are polynomial-time. -/
example :
    let C : List Bool → List Bool := fun x => x ++ x
    (∃! wstar : BitString (avoidWitnessLen 1),
      ∀ w' : BitString (avoidWitnessLen 1),
        twoTreeOrderLt C 1 (List.ofFn w') (List.ofFn wstar) = false) ∧
    (∃ wstar : BitString (avoidWitnessLen 1),
      (twoTreeExtract C 1 (List.ofFn wstar)).length = 2 ∧
      twoTreeExtract C 1 (List.ofFn wstar) ≠ [false, false] ∧
      twoTreeExtract C 1 (List.ofFn wstar) ≠ [true, true]) ∧
    ComputableInPolyTime (fun p : List Bool × List Bool => twoTreeOrderLt C 1 p.1 p.2)
      (encProd encBits encBits) encBool ∧
    ComputableInPolyTime (fun w : List Bool => twoTreeExtract C 1 w) encBits encBits := by
  intro C
  have hC : ∀ x : List Bool, x.length = 1 → (C x).length = 2 * 1 := fun x hx => by simp [C, hx]
  have hord := isStrictLinearOrder_twoTreeOrderLt C 1
  obtain ⟨wstar, hmin, huniq⟩ := exists_unique_min_of_isStrictLinearOrder hord
  obtain ⟨hlen, hnon⟩ := twoTreeExtract_min_spec (C := C) (N := 1) le_rfl hC hmin
  refine ⟨⟨wstar, hmin, huniq⟩,
    ⟨wstar, hlen, (hnon [false] rfl).symm, (hnon [true] rfl).symm⟩, ?_, ?_⟩
  · exact computableInPolyTime_twoTreeOrderLt (encP := encBool) (par := fun _ => false)
      (N := fun _ => 1) (w₁ := Prod.fst) (w₂ := Prod.snd) (C := fun _ x => C x)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by dsimp only [C]; fun_prop)
  · exact computableInPolyTime_twoTreeExtract (encP := encBool) (par := fun _ => false)
      (N := fun _ => 1) (w := id) (C := fun _ x => C x)
      (by fun_prop) (by fun_prop) (by fun_prop) (by dsimp only [C]; fun_prop)

end CslibFrontierTests.L2PHistreeOrder
