/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Modular translation of evaluation points

`translatedPoint` adds two coordinate lists modulo the supplied modulus, ignoring surplus
entries and padding absent entries with zero. Its polynomial-time certificate charges a
unary output arity, binary modulus, and both lists of binary coordinates. This preprocessing
is used before a single coefficient-extraction sum.

Adapted from
[lean-canny](https://github.com/edemaine/lean-canny/blob/970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/CountingHierarchy/TranslatedPoint.lean).
-/

public section

namespace Cslib.Complexity.RealAlgebraic

open Cslib Turing.MultiTapeTM

/-- Add two zero-padded coordinate lists modulo `p`, returning exactly `n` entries. -/
@[expose] def translatedPoint (p n : ℕ) (z y : List ℕ) : List ℕ :=
  (List.range n).map (fun i => ((z[i]?.getD 0) + (y[i]?.getD 0)) % p)

@[simp] theorem translatedPoint_length (p n : ℕ) (z y : List ℕ) :
    (translatedPoint p n z y).length = n := by simp [translatedPoint]

theorem translatedPoint_get {p n i : ℕ} (z y : List ℕ) (hi : i < n) :
    (translatedPoint p n z y)[i]?.getD 0 = ((z[i]?.getD 0) + (y[i]?.getD 0)) % p := by
  simp [translatedPoint, hi]

theorem translatedPoint_polyTime {α : Type} {enc : α ↪ List Bool}
    {p n : α → ℕ} {z y : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hz : ComputableInPolyTime z enc (encList encNat))
    (hy : ComputableInPolyTime y enc (encList encNat)) :
    ComputableInPolyTime (fun w => translatedPoint (p w) (n w) (z w) (y w))
      enc (encList encNat) := by
  have _ := @ComputableInPolyTime.binary_mod'
  simp only [translatedPoint, ← List.getD_eq_getElem?_getD]
  polytime

end Cslib.Complexity.RealAlgebraic
