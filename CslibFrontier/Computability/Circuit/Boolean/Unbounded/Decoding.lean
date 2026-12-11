/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Total decoders for extended unbounded fan-in circuit codes

`Cslib.Circuits.Boolean.Unbounded.encExtOp` encodes operations of the extended unbounded fan-in
basis (`NOT`, unbounded `AND`/`OR`, and an extra gate family such as `MOD_m`) in unary by their
number `ExtOp.toNat`, and `Circuit.encCode encExtOp` encodes raw gate lists and output wire lists.
`decExtOp` and `decExtCode` are total polynomial-time decoders for these encodings: they read every
word and invert the encodings on their images.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.decExtOp`: total polynomial-time decoder for `encExtOp`.
* `Cslib.Circuits.Boolean.Unbounded.decExtCode`: total polynomial-time decoder for raw
  `extSignature` circuit codes `Circuit.encCode encExtOp`.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Turing.MultiTapeTM

/-- Bijective inverse of `ExtOp.toNat` on `ℕ`. -/
private def extOpOfNat : ℕ → ExtOp
  | 0 => .ac .not
  | n + 1 =>
    match n % 3 with
    | 0 => .ac (.and (n / 3))
    | 1 => .ac (.or (n / 3))
    | _ => .gate (n / 3)

private theorem extOpOfNat_toNat (op : ExtOp) : extOpOfNat op.toNat = op := by
  rcases op with (_ | m | m) | m
  · rfl
  · simp [ExtOp.toNat, extOpOfNat]
  · simp [ExtOp.toNat, extOpOfNat, show (3 * m + 1) % 3 = 1 by omega,
      show (3 * m + 1) / 3 = m by omega]
  · simp [ExtOp.toNat, extOpOfNat, show (3 * m + 2) % 3 = 2 by omega,
      show (3 * m + 2) / 3 = m by omega]

private theorem toNat_extOpOfNat (k : ℕ) : (extOpOfNat k).toNat = k := by
  cases k with
  | zero => rfl
  | succ n =>
    simp only [extOpOfNat]
    have hdiv := Nat.div_add_mod n 3
    have hlt := Nat.mod_lt n (by decide : 0 < 3)
    rcases hm : n % 3 with _ | _ | _ | r <;> simp only [ExtOp.toNat] <;> omega

/-- Total polynomial-time decoder for `Unbounded.encExtOp`. -/
def decExtOp : Decoder encExtOp :=
  Decoder.map Decoder.unary extOpOfNat ExtOp.toNat extOpOfNat_toNat fun k =>
    congrArg encUnary (toNat_extOpOfNat k)

/-- Total polynomial-time decoder for raw `Unbounded.extSignature` circuit codes. -/
def decExtCode : Decoder (Circuit.encCode encExtOp) :=
  Decoder.pair (Decoder.list (Decoder.pair decExtOp (Decoder.list Decoder.nat)))
    (Decoder.list Decoder.nat)

end Cslib.Circuits.Boolean.Unbounded
