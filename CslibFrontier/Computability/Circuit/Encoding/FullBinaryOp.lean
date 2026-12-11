/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Init
public import Mathlib.Logic.Embedding.Basic

/-!
# Canonical bit-word encoding of binary full-basis operations (`B₂`)

Provides the canonical 2-to-5-bit prefix-free encoding `Cslib.Circuits.encB2Op` of
`(fullSignature 2 Bool).Op` (`FullOp 2 Bool`), encoding nullary constants `.con b` as `[false, b]`
and binary operations `.fn f` as `[true, f 00, f 01, f 10, f 11]`, together with its uniform
bit-length bound `length_encB2Op_le`. Finiteness of `(fullSignature 2 Bool).Op` is already provided
by `Cslib.Computability.Circuit.Finite`.

## Main definitions

* `Cslib.Circuits.encB2Op`: injective 2-to-5-bit prefix-free encoding of
  `(fullSignature 2 Bool).Op` into `List Bool`.

## Main results

* `Cslib.Circuits.length_encB2Op_le`: every `(fullSignature 2 Bool).Op` encodes in at most `5` bits
  under `encB2Op`.
-/

public section

namespace Cslib.Circuits

/-- Canonical 2-to-5-bit prefix-free encoding of `(fullSignature 2 Bool).Op`: `[false, b]` for
nullary constants `.con b` (`2` bits), and `[true, f 00, f 01, f 10, f 11]` for binary operations
`.fn f` (`5` bits). -/
@[expose] def encB2Op : (fullSignature 2 Bool).Op ↪ List Bool where
  toFun
    | .con b => [false, b]
    | .fn f =>
      [true, f (fun _ => false), f (fun i => i == 1), f (fun i => i == 0), f (fun _ => true)]
  inj' := by
    rintro (f₁ | b₁) (f₂ | b₂) h
    · simp only [List.cons.injEq, true_and, and_true] at h
      obtain ⟨h00, h01, h10, h11⟩ := h
      congr 1
      funext u
      have hu : u = (match u 0, u 1 with
          | false, false => fun _ => false
          | false, true => fun i => i == 1
          | true, false => fun i => i == 0
          | true, true => fun _ => true) := by
        funext ⟨v, hv⟩
        match v, hv with
        | 0, _ => change u 0 = _; cases u 0 <;> cases u 1 <;> rfl
        | 1, _ => change u 1 = _; cases u 0 <;> cases u 1 <;> rfl
        | v + 2, hv => exact absurd hv (by omega)
      rw [hu]
      cases u 0 <;> cases u 1 <;> assumption
    · cases h
    · cases h
    · simp only [List.cons.injEq, and_true, true_and] at h
      exact congrArg FullOp.con h

/-- `encB2Op` encodes a nullary constant `.con b` as `[false, b]`. -/
@[simp] theorem encB2Op_con (b : Bool) : encB2Op (.con b) = [false, b] := rfl

/-- `encB2Op` encodes a binary operation `.fn f` by tag `true` followed by its 4-bit truth table. -/
@[simp] theorem encB2Op_fn (f : (Fin 2 → Bool) → Bool) :
    encB2Op (.fn f) =
      [true, f (fun _ => false), f (fun i => i == 1), f (fun i => i == 0), f (fun _ => true)] :=
  rfl

/-- Every `(fullSignature 2 Bool).Op` encodes in at most `5` bits under `encB2Op`. -/
theorem length_encB2Op_le (op : (fullSignature 2 Bool).Op) : (encB2Op op).length ≤ 5 := by
  cases op with
  | con _ => exact (show 2 ≤ 5 by decide)
  | fn _ => exact le_rfl

end Cslib.Circuits
