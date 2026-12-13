/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.Nat.Bitwise

/-!
# Explicit degrees for binary bitwise operations and shifts

Bitwise operations consume both binary inputs in one zip-transducer pass. A
binary shift count is read by a bounded fold and converted to a unary offset.
The bound keeps all intermediate lengths linear even when the binary shift
count represents a very large natural number.

`natBitwise` gives the general bound behind `natAnd` and `natXor`.
`binaryMinUnary` caps the offset for `natShiftRight`. The companion `natTwoPowUnary`
writes a power of two when its exponent is already unary.
-/

public section

namespace Turing.MultiTapeTM.ComputableInDegree

private def bitwiseZip (op : Bool → Bool → Bool) : ZipTransducer Unit where
  q₀ := ()
  step _ x := ((), [op (x.1.getD false) (x.2.getD false)])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private theorem bitwiseZip_value (op : Bool → Bool → Bool) (hz : op false false = false)
    (u v : List Bool) :
    ofBits ((bitwiseZip op).run () u v) = Nat.bitwise op (ofBits u) (ofBits v) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil]; exact Nat.bitwise_zero.symm
    | cons b v ih =>
      rw [ZipTransducer.run_nil_cons]
      change Nat.bit (op false b) (ofBits ((bitwiseZip op).run () [] v)) =
        Nat.bitwise op (Nat.bit false 0) (Nat.bit b (ofBits v))
      rw [ih, Nat.bitwise_bit hz]
      rfl
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      change Nat.bit (op a false) (ofBits ((bitwiseZip op).run () u [])) =
        Nat.bitwise op (Nat.bit a (ofBits u)) (Nat.bit false 0)
      rw [ih, Nat.bitwise_bit hz]
      rfl
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      change Nat.bit (op a b) (ofBits ((bitwiseZip op).run () u v)) =
        Nat.bitwise op (Nat.bit a (ofBits u)) (Nat.bit b (ofBits v))
      rw [ih, Nat.bitwise_bit hz]

/-- Binary conjunction, disjunction and XOR are instances of a linear digitwise operation. -/
theorem natBitwise (op : Bool → Bool → Bool) (hz : op false false = false) :
    ComputableInDegree (fun p : ℕ × ℕ => Nat.bitwise op p.1 p.2)
      (encProd encNat encNat) encNat 1 1 := by
  have hraw := (bitwiseZip op).computableInDegree
    (f := fun p : ℕ × ℕ => (bitwiseZip op).run () p.1.bits p.2.bits)
    (enc₁ := encNat) (enc₂ := encNat) (encOut := encBits) (fun _ => rfl)
  have hnormalize := ComputableInO.bitsToNat.computableInDegree (d := 1) (e := 1)
    ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl
  refine ((hnormalize.comp hraw).mono (d' := 1) (e' := 1)).of_enc_eq fun p => ?_
  change encNat (Nat.bitwise op p.1 p.2) =
    encNat (ofBits ((bitwiseZip op).run () p.1.bits p.2.bits))
  rw [bitwiseZip_value op hz]
  simp only [ofBits, Nat.foldr_bit_bits]

/-- Bitwise conjunction has linear time and output length. -/
theorem natAnd :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 &&& p.2) (encProd encNat encNat) encNat 1 1 :=
  (natBitwise and rfl).of_enc_eq fun p =>
    congrArg encNat <| Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_bitwise rfl, Nat.testBit_and]

/-- Bitwise XOR has linear time and output length. -/
theorem natXor :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 ^^^ p.2) (encProd encNat encNat) encNat 1 1 :=
  (natBitwise xor rfl).of_enc_eq fun p =>
    congrArg encNat <| Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_bitwise rfl, Nat.testBit_xor]

private theorem cappedStep :
    ComputableInDegree (fun p : (ℕ × ℕ) × Bool =>
      let ((cap, value), bit) := p
      min cap (2 * value + bit.toNat))
      (encProd (encProd encUnary encUnary) encBool) encUnary 2 1 := by
  have ha := (fst (encProd encUnary encUnary) encBool).fst'
  have hv := (fst (encProd encUnary encUnary) encBool).snd'
  have hb := (of_finite (encIn := encBool) (encMid := encUnary) Bool.toNat).comp
    (snd (encProd encUnary encUnary) encBool)
  have hv₂ := unaryAdd hv hv (d := 1) (e := 1) (by decide) (by decide)
  have hsum := unaryAdd hv₂ hb (d := 1) (e := 1) (by decide) (by decide)
  refine ((unary_min.comp (ha.prod hsum)).mono
    (d' := 2) (e' := 1)).of_enc_eq fun p => ?_
  obtain ⟨⟨cap, value⟩, bit⟩ := p
  simp only [Function.comp_def, two_mul]

private theorem natBitsLinear : ComputableInDegree Nat.bits encNat encBits 1 1 :=
  of_eq fun _ => rfl

/-- The minimum of a unary cap and a binary count is cubic with linear unary output. -/
theorem binaryMinUnary :
    ComputableInDegree (fun p : ℕ × ℕ => min p.1 p.2)
      (encProd encUnary encNat) encUnary 3 1 := by
  have hd : ComputableInDegree (fun p : ℕ × ℕ => p.2.bits.reverse)
      (encProd encUnary encNat) encBits 1 1 :=
    (bitsReverse.comp (natBitsLinear.comp (snd encUnary encNat))).mono
  have h := foldlWith (par := Prod.fst)
    (step := fun cap value bit => min cap (2 * value + bit.toNat))
    (encA := encBool) (encB := encUnary) (fst encUnary encNat) hd (const 0) cappedStep
    (B := Prod.fst) (b := 1)
    ⟨1, fun p => by simp only [length_encProd, encUnary_apply, List.length_replicate,
      pow_one, one_mul]; omega⟩
    (fun p i _ => by
      simpa only [encUnary_apply, List.length_replicate, Cslib.BitString.boundedBinaryValue] using
        Cslib.BitString.boundedBinaryValue_le p.1 (p.2.bits.reverse.take i))
  refine (h.mono (d' := 3) (e' := 1)).of_enc_eq fun p => ?_
  rw [← Cslib.BitString.boundedBinaryValue, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits]

/-- Right shift is cubic by using the dividend's bit length as the unary cut cap. -/
theorem natShiftRight :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 >>> p.2) (encProd encNat encNat) encNat 3 1 := by
  have hx := natBitsLinear.comp (fst encNat encNat)
  have hsize : ComputableInDegree List.length encBits encUnary 1 1 :=
    ComputableInO.lengthUnary.computableInDegree
      ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl
  have hcap := binaryMinUnary.comp ((hsize.comp hx).prod (snd encNat encNat))
  refine ((bitsDrop.comp (hx.prod hcap)).mono (d' := 3) (e' := 1)).of_enc_eq fun p => ?_
  change (p.1 >>> p.2).bits = p.1.bits.drop (min p.1.bits.length p.2)
  rw [Nat.bits_shiftRight, Nat.min_comm]
  exact List.drop_eq_drop_min

/-- Write a power of two in binary from its unary exponent in linear time. -/
theorem natTwoPowUnary : ComputableInDegree (fun n : ℕ => 2 ^ n) encUnary encNat 1 1 :=
  (two_pow_length encUnary).of_enc_eq fun n => by
    simp only [encUnary_apply, List.length_replicate]

end Turing.MultiTapeTM.ComputableInDegree
