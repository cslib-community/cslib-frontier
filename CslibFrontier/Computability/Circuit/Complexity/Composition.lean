/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Computability/Circuit/Complexity.lean`)

public import Cslib.Computability.Circuit.Complexity

/-!
# Composition with retained inputs and with rewiring

A form of the composition rule `complexity_comp_le` for circuits that keep their inputs: computing
`f` and then a function `g` of both the inputs and the values of `f` costs at most the sum of their
complexities (`Cslib.Circuits.complexity_comp_append_le`). The inputs reach `g` by wiring, which
costs nothing, alongside a circuit for `f`.

Rewiring only the inputs or only the outputs of `f` costs no extra gates
(`Cslib.Circuits.complexity_comp_wiring_le`, `Cslib.Circuits.complexity_wiring_comp_le`).

## Main results

* `Cslib.Circuits.complexity_comp_append_le`: a function of the inputs and of the values of `f`
  costs at most the complexity of `f` plus its own complexity.
* `Cslib.Circuits.complexity_comp_wiring_le`, `Cslib.Circuits.complexity_wiring_comp_le`: rewiring
  the inputs or the outputs of `f` costs no extra gates.
-/

public section

namespace Cslib.Circuits

variable {σ : Signature} {U : Type*} {I : Interpretation σ U} [I.IsComplete] {n m p : ℕ}

/-- Computing `f` and then a function `g` of the inputs and of the values of `f` costs at most the
sum of their complexities: the inputs reach `g` by wiring. -/
theorem complexity_comp_append_le (f : (Fin n → U) → Fin m → U)
    (g : (Fin (n + m) → U) → Fin p → U) :
    complexity I (fun x => g (Fin.append x (f x))) ≤ complexity I f + complexity I g := by
  have h := complexity_comp_le (I := I) (fun x => Fin.append (x ∘ id) (f x)) g
  have happ := complexity_append_le (I := I) (fun x : Fin n → U => x ∘ id) f
  rw [complexity_wiring, zero_add] at happ
  exact h.trans (Nat.add_le_add_right happ _)

/-- Precomposing with an input rewiring costs no extra gates. -/
theorem complexity_comp_wiring_le (w : Fin m → Fin n) (f : (Fin m → U) → Fin p → U) :
    complexity I (fun x => f (x ∘ w)) ≤ complexity I f :=
  (complexity_comp_le (I := I) (fun x : Fin n → U => x ∘ w) f).trans_eq <| by
    rw [complexity_wiring, zero_add]

/-- Rewiring the outputs costs no extra gates. -/
theorem complexity_wiring_comp_le (f : (Fin n → U) → Fin m → U) (w : Fin p → Fin m) :
    complexity I (fun x => f x ∘ w) ≤ complexity I f :=
  (complexity_comp_le (I := I) f fun y => y ∘ w).trans_eq <| by
    rw [complexity_wiring, add_zero]

end Cslib.Circuits
