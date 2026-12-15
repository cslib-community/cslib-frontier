/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Tactic.RealizePPT

/-! # Total fixed-width bit-string decoding

A raw fixed-width bit string `Cslib.BitString k = Fin k → Bool` is read from its first `k`
positions, padding short words with `false` and ignoring trailing bits beyond index `k`.

## Main definitions

* `Turing.MultiTapeTM.Decoder.bitString`: total polynomial-time decoder for `encBitString k`.
-/

public section

namespace Turing.MultiTapeTM

private def bitPad : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, w => w.headD false :: bitPad k w.tail

private theorem bitPad_eq_ofFn (k : ℕ) (w : List Bool) :
    bitPad k w = List.ofFn (fun i : Fin k => w.getD i.val false) := by
  induction k generalizing w with
  | zero => simp [bitPad]
  | succ k ih =>
    rw [bitPad, ih w.tail, List.ofFn_succ]
    refine congrArg₂ (· :: ·) ?_ (congrArg List.ofFn (funext fun i => ?_))
    · cases w <;> rfl
    · cases w <;> simp

private theorem computable_bitPad (k : ℕ) :
    ComputableInPolyTime (bitPad k) encBits encBits := by
  induction k with
  | zero => exact ComputableInPolyTime.const []
  | succ k ih =>
    have hrec : ComputableInPolyTime (fun w : List Bool => bitPad k w.tail) encBits encBits :=
      ih.comp ComputableInPolyTime.bitsTail
    exact (by realize_ppt :
      ComputableInPolyTime (fun w : List Bool => w.headD false :: bitPad k w.tail) encBits encBits)

namespace Decoder

/-- Decode fixed-width bit strings `BitString k` under `encBitString k` by reading the first `k`
bits and defaulting missing positions to `false`. -/
def bitString (k : ℕ) : Decoder (encBitString k) where
  decode w := fun i => w.getD i.val false
  decode_enc x := funext fun i => by
    simp [encBitString_apply, List.getD_eq_getElem?_getD]
  computable := ((computable_bitPad k).of_enc_eq fun w => by
    simp [encBitString_apply, bitPad_eq_ofFn]).exists_degree

end Decoder

end Turing.MultiTapeTM
