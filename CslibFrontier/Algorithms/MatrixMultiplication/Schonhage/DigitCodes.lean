/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Alphabets

/-!
# Flat digit dictionaries for Schönhage's tensor alphabets

Canonical `Fin 7` and `Fin 10` digit enumerations for the left, right, term, and output alphabets
of Schönhage's rank-10 partial matrix multiplication tensor, together with the flat encoding
coefficient table. Outer variables occupy the low digits (`0..2` for left/right, row-major `0..8`
for terms/outputs) and inner variables occupy the high digits (`3..6` row-major for `p`/`q`, `9`
for `P0`/`z0`).

These are pure finite equivalences and integer tables shared between Word-RAM and multi-tape TM
implementations; no machine semantics or cost bounds appear here.

## Main definitions

* `DigitCodes.leftAt`, `DigitCodes.rightAt`, `DigitCodes.termAt`, `DigitCodes.outputAt`:
  flat digit maps into `LeftVar`, `RightVar`, `Term`, and `OutVar`.
* `DigitCodes.leftDigits`, `DigitCodes.rightDigits`, `DigitCodes.termDigits`,
  `DigitCodes.outputDigits`: executable equivalences with `Fin 7` and `Fin 10`.
* `DigitCodes.coefficients`: combined left/right `{0, 1, -1}` encoding coefficient table.

## Main results

* `DigitCodes.coefficients_values`: every entry of `coefficients` lies in `{0, 1, -1}`.

## References

Digit conventions adapted from [AlmanWilliams2026, Section 2.4] and Anthropic's formal-math
revision `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`.
-/

@[expose] public section

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage.DigitCodes

/-- Seven variable digits: the three outer variables, then the four inner variables. -/
def leftAt (s : Fin 7) : LeftVar :=
  if h : s.val < 3 then .x ⟨s.val, h⟩
  else .p ⟨(s.val - 3) / 2, by omega⟩ ⟨(s.val - 3) % 2, Nat.mod_lt _ (by decide)⟩

/-- Right-variable digits use the same order as the left-variable digits. -/
def rightAt (s : Fin 7) : RightVar :=
  if h : s.val < 3 then .y ⟨s.val, h⟩
  else .q ⟨(s.val - 3) / 2, by omega⟩ ⟨(s.val - 3) % 2, Nat.mod_lt _ (by decide)⟩

/-- Row-major order on the nine `P` terms, followed by `P0`. -/
def termAt (t : Fin 10) : Term :=
  if h : t.val < 9 then .P ⟨t.val / 3, by omega⟩ ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩
  else .P0

/-- Row-major order on the nine outer outputs `z i j`, followed by the inner output `z0`. -/
def outputAt (t : Fin 10) : OutVar :=
  match termAt t with
  | .P i j => .z i j
  | .P0 => .z0

/-- Executable flat address digits for the seven left variables. `LeftVar.equiv` instead
exposes their mathematical sum carrier `Fin 3 ⊕ (Fin 2 × Fin 2)`. This dictionary gives a
single `Fin 7` digit for each variable, for flat array layouts. -/
def leftDigits : Fin 7 ≃ LeftVar where
  toFun := leftAt
  invFun
    | .x i => ⟨i.val, by omega⟩
    | .p i j => ⟨3 + 2 * i.val + j.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Executable flat address digits for the seven right variables. `RightVar.equiv` instead
exposes their mathematical sum carrier `Fin 3 ⊕ (Fin 2 × Fin 2)`. This dictionary gives a
single `Fin 7` digit for each variable, in the same order as `leftDigits`. -/
def rightDigits : Fin 7 ≃ RightVar where
  toFun := rightAt
  invFun
    | .y j => ⟨j.val, by omega⟩
    | .q i j => ⟨3 + 2 * i.val + j.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Executable flat address digits for all ten terms. `Term.equiv` instead exposes their
mathematical carrier `Option (Fin 3 × Fin 3)`. The flat dictionary uses `Fin 10`, with
row-major `P i j` at digit `3*i+j` and `P0` at digit 9. -/
def termDigits : Fin 10 ≃ Term where
  toFun := termAt
  invFun
    | .P i j => ⟨3 * i.val + j.val, by omega⟩
    | .P0 => 9
  left_inv := by decide
  right_inv := by decide

/-- Output digits follow their private terms in the term-digit numbering. -/
def outputDigits : Fin 10 ≃ OutVar where
  toFun := outputAt
  invFun z := termDigits.symm z.privateTerm
  left_inv := by decide
  right_inv := by decide

/-- The left and right coefficient tables, with digits made explicit. -/
def coefficients (rightSide : Bool) (t : Fin 10) (s : Fin 7) : ℤ :=
  if rightSide then psi (termAt t) (rightAt s) else phi (termAt t) (leftAt s)

/-- Every actual coefficient is zero, one or minus one. -/
theorem coefficients_values (side : Bool) (t : Fin 10) (s : Fin 7) :
    coefficients side t s = 0 ∨ coefficients side t s = 1 ∨ coefficients side t s = -1 := by
  decide +revert

end Cslib.Algorithms.MatrixMultiplication.Schonhage.DigitCodes
