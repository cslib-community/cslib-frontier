/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Total decoding of canonical-order fixed-length finite functions

Totally decodes fixed-length tuples `Fin k → α` encoded by `Turing.MultiTapeTM.encFinFn`
recursively by splitting off the head entry and pairing it with the tail via `Decoder.pair`.

## Main definitions

* `Turing.MultiTapeTM.Decoder.finFn`: total polynomial-time decoder retracting `encFinFn`.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Decoder

/-- Total polynomial-time decoder for `encFinFn k enc`. -/
def finFn {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) :
    (k : ℕ) → Decoder (encFinFn k enc)
  | 0 => Decoder.unit.map (fun _ => Fin.elim0) (fun _ => ()) (fun _ => funext fun i => i.elim0)
      (fun _ => by simp [encFinFn_apply])
  | k + 1 => (D.pair (finFn D k)).map
      (fun p => Fin.cons p.1 p.2) (fun v => (v 0, Fin.tail v))
      (fun v => Fin.cons_self_tail v)
      (fun p => by
        rw [encFinFn_apply, List.ofFn_succ, encList_cons, encProd_apply, encFinFn_apply]
        simp [Fin.cons_zero, Fin.cons_succ])

end Turing.MultiTapeTM.Decoder

end
