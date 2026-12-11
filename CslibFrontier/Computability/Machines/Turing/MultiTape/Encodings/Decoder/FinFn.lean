/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Total decoding of fixed-length finite functions

Encodes and totally decodes fixed-length tuples `Fin k → α` recursively by splitting off the head
entry via `Fin.consEquiv` and pairing it with the tail via `encProd` / `Decoder.pair`.

## Main definitions

* `Turing.MultiTapeTM.Decoder.finFnEnc`: recursive framed binary encoding of `Fin k → α`.
* `Turing.MultiTapeTM.Decoder.finFn`: total polynomial-time decoder retracting `finFnEnc`.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Decoder

/-- Recursive framed binary encoding of `Fin k → α`, pairing the head entry with the tail via
`Fin.consEquiv` and `encProd`. -/
def finFnEnc {α : Type} (enc : α ↪ List Bool) : (k : ℕ) → (Fin k → α) ↪ List Bool
  | 0 => ⟨fun _ => [], fun _ _ _ => funext fun i => i.elim0⟩
  | k + 1 =>
    (Fin.consEquiv (fun _ : Fin (k + 1) => α)).symm.toEmbedding.trans (encProd enc (finFnEnc enc k))

/-- Total polynomial-time decoder for `finFnEnc enc k`. -/
def finFn {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) :
    (k : ℕ) → Decoder (finFnEnc enc k)
  | 0 => Decoder.unit.map (fun _ => Fin.elim0) (fun _ => ()) (fun _ => funext fun i => i.elim0)
      (fun _ => rfl)
  | k + 1 => (D.pair (finFn D k)).mapEquiv (Fin.consEquiv (fun _ : Fin (k + 1) => α)).symm

end Turing.MultiTapeTM.Decoder

end
