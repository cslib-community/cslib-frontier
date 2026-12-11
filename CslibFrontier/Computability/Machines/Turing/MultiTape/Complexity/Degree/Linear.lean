/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Strict linear-time Boolean and binary arithmetic primitives for `ComputableInDegree`

Reusable degree-`(1, 1)` (`ComputableInDegree ... 1 1`) combinators on Booleans, conditionals, and
binary/unary natural-number bit operations:

## Main results

* `Turing.MultiTapeTM.ComputableInDegree.const_one`, `.comp_one`, `.boolAnd`, `.boolOr`,
  `.ite_one`, `.natAdd_one`, `.natEq_one`, `.natLt_one`, `.natLe_one`, `.natEqConst`:
  linear-time constants, composition, Boolean connectives, comparisons, and branching.
* `Turing.MultiTapeTM.ComputableInDegree.natSizeUnary`: binary bit-length in unary.
* `Turing.MultiTapeTM.ComputableInDegree.modTwoPowNat`, `.shiftRightNat`, `.shiftLeftNat`,
  `.natTestBit`: strict linear-time binary bit-slicing, power-of-two shifts, and bit indexing.
* `Turing.MultiTapeTM.ComputableInDegree.natToUnary_of_le`: linearly bounded binary-to-unary
  conversion.
-/

public section

namespace Turing.MultiTapeTM.ComputableInDegree

/-- A constant function has degree `(1, 1)`. -/
theorem const_one {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (b : β) :
    ComputableInDegree (fun _ : α => b) encIn encOut 1 1 :=
  (ComputableInDegree.const b).mono (d' := 1) (e' := 1) (by decide) (by decide)

/-- Composition of two degree-`(1, 1)` functions has degree `(1, 1)`. -/
theorem comp_one {α β γ : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : α → β}
    (hf : ComputableInDegree f encB encC 1 1)
    (hg : ComputableInDegree g encA encB 1 1) :
    ComputableInDegree (fun x => f (g x)) encA encC 1 1 :=
  (hf.comp hg).mono (d' := 1) (e' := 1) (by decide) (by decide)

/-- Boolean conjunction of two linear-time predicates has degree `(1, 1)`. -/
theorem boolAnd {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInDegree f enc encBool 1 1)
    (hg : ComputableInDegree g enc encBool 1 1) :
    ComputableInDegree (fun a => f a && g a) enc encBool 1 1 :=
  ((ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun p : Bool × Bool => p.1 && p.2).comp (hf.prod hg)).mono (d' := 1) (e' := 1)
    (by decide) (by decide)

/-- Boolean disjunction of two linear-time predicates has degree `(1, 1)`. -/
theorem boolOr {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInDegree f enc encBool 1 1)
    (hg : ComputableInDegree g enc encBool 1 1) :
    ComputableInDegree (fun a => f a || g a) enc encBool 1 1 :=
  ((ComputableInDegree.of_finite (encIn := encProd encBool encBool) (encMid := encBool)
    fun p : Bool × Bool => p.1 || p.2).comp (hf.prod hg)).mono (d' := 1) (e' := 1)
    (by decide) (by decide)

/-- Branching between two linear-time functions on a linear-time Boolean condition has
degree `(1, 1)`. -/
theorem ite_one {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {c : α → Bool} {f g : α → β}
    (hc : ComputableInDegree c encIn encBool 1 1)
    (hf : ComputableInDegree f encIn encOut 1 1)
    (hg : ComputableInDegree g encIn encOut 1 1) :
    ComputableInDegree (fun a => if c a then f a else g a) encIn encOut 1 1 :=
  (hc.ite (hf.restrict _) (hg.restrict _)).mono (d' := 1) (e' := 1) (by decide) (by decide)

/-- Binary addition of two linear-time natural-number functions has degree `(1, 1)`. -/
theorem natAdd_one {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1)
    (hg : ComputableInDegree g enc encNat 1 1) :
    ComputableInDegree (fun a => f a + g a) enc encNat 1 1 :=
  (ComputableInDegree.natAdd.comp (hf.prod hg)).mono (d' := 1) (e' := 1) (by decide) (by decide)

/-- Binary natural-number equality of two degree-`(1, 1)` functions has degree `(1, 1)`. -/
theorem natEq_one {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1)
    (hg : ComputableInDegree g enc encNat 1 1) :
    ComputableInDegree (fun a => decide (f a = g a)) enc encBool 1 1 :=
  comp_one ComputableInDegree.natEq (hf.prod hg)

/-- Binary natural-number strict inequality of two degree-`(1, 1)` functions has degree `(1, 1)`. -/
theorem natLt_one {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1)
    (hg : ComputableInDegree g enc encNat 1 1) :
    ComputableInDegree (fun a => decide (f a < g a)) enc encBool 1 1 :=
  comp_one ComputableInDegree.natLt (hf.prod hg)

/-- Binary natural-number non-strict inequality of two degree-`(1, 1)` functions has
degree `(1, 1)`. -/
theorem natLe_one {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1)
    (hg : ComputableInDegree g enc encNat 1 1) :
    ComputableInDegree (fun a => decide (f a ≤ g a)) enc encBool 1 1 :=
  comp_one ComputableInDegree.natLe (hf.prod hg)

/-- Equality of a degree-`(1, 1)` binary natural-number function with a constant has
degree `(1, 1)`. -/
theorem natEqConst {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInDegree f enc encNat 1 1) (c : ℕ) :
    ComputableInDegree (fun a => decide (f a = c)) enc encBool 1 1 :=
  natEq_one hf (const_one c)

/-- Streaming transducer replacing every bit by a fixed bit `b`. -/
private def constBitT (b : Bool) : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [b])
  final _ := []
  length_step_le _ _ := by simp only [List.length_singleton, Nat.one_le_ofNat]
  length_final_le _ := by simp only [List.length_nil, Nat.zero_le]

private theorem run_constBitT (b : Bool) (w : List Bool) :
    (constBitT b).run () w = List.replicate w.length b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change [b] ++ (constBitT b).run () w = List.replicate (w.length + 1) b
    rw [ih, List.replicate_succ, List.singleton_append]

/-- Binary bit-length `Nat.size` in unary (`encNat → encUnary`) in strict linear time. -/
theorem natSizeUnary : ComputableInDegree Nat.size encNat encUnary 1 1 :=
  ComputableInDegree.of_transducer (constBitT true) fun n => by
    rw [encUnary_apply, encNat_apply, run_constBitT, Nat.size_eq_bits_len]

/-- Converting a binary natural number `f a` to unary in strict linear time whenever `f a` is
linearly bounded by `|(encIn a)|`. -/
theorem natToUnary_of_le {α : Type*} {encIn : α ↪ List Bool} {f : α → ℕ} {C : ℕ}
    (hf : ComputableInDegree f encIn encNat 1 1)
    (hle : ∀ a, f a ≤ C * (encIn a).length + C) :
    ComputableInDegree f encIn encUnary 1 1 := by
  have hcomp := ComputableInO.natToUnary.comp hf.inO_one
  have hbound : DegreeBounded (fun a => (encIn a).length)
      (fun a => (encIn a).length + f a) 1 :=
    ⟨C + 1, fun a => by
      have h1 := hle a
      dsimp only
      rw [pow_one, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
      omega⟩
  exact hcomp.computableInDegree hbound hbound le_rfl

private theorem testBit_ofBits (l : List Bool) (i : ℕ) :
    (ofBits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil =>
    simp only [ofBits, List.foldr_nil, Nat.zero_testBit, List.getD_nil]
  | cons b l ih =>
    cases i with
    | zero =>
      simp only [ofBits, List.foldr_cons, Nat.testBit_bit_zero, List.getD_cons_zero]
    | succ i =>
      simp only [ofBits, List.foldr_cons, Nat.testBit_bit_succ, List.getD_cons_succ]
      exact ih i

private theorem ofBits_take_bits (n k : ℕ) : ofBits (n.bits.take k) = n % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_ofBits, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp only [hi, decide_true, Bool.true_and, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hi, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
    rfl
  · rw [decide_eq_false hi, Bool.false_and, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [List.length_take]; omega), Option.getD_none]

/-- Remainder modulo `2 ^ k` (`n % 2 ^ k`) for binary `n` and unary `k` in strict linear time. -/
theorem modTwoPowNat :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 % 2 ^ p.2) (encProd encNat encUnary) encNat 1 1 := by
  have hofBits : ComputableInDegree ofBits encBits encNat 1 1 :=
    ComputableInO.bitsToNat.computableInDegree DegreeBounded.self DegreeBounded.self le_rfl
  have htake : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits.take p.2)
      (encProd encNat encUnary) encBits 1 1 :=
    ComputableInDegree.bitsTake.of_encIn_eq (fun p : ℕ × ℕ => (p.1.bits, p.2)) fun _ => rfl
  exact ((hofBits.comp htake).mono (d' := 1) (e' := 1) (by decide) (by decide)).of_enc_eq
    fun p => by simp only [Function.comp_apply, ofBits_take_bits]

/-- Right shift (`n / 2 ^ k`) for binary `n` and unary `k` in strict linear time. -/
theorem shiftRightNat :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 / 2 ^ p.2) (encProd encNat encUnary) encNat 1 1 := by
  have hdrop : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits.drop p.2)
      (encProd encNat encUnary) encBits 1 1 :=
    ComputableInDegree.bitsDrop.of_encIn_eq (fun p : ℕ × ℕ => (p.1.bits, p.2)) fun _ => rfl
  exact hdrop.of_enc_eq fun p => by
    rw [encNat_apply, encBits_apply, ← Nat.shiftRight_eq_div_pow, Nat.bits_shiftRight]

private theorem bits_mul_two_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (n * 2 ^ k).bits = List.replicate k false ++ n.bits := by
  induction k with
  | zero => simp only [pow_zero, Nat.mul_one, List.replicate_zero, List.nil_append]
  | succ k ih =>
    have hne : n * 2 ^ k ≠ 0 := Nat.mul_ne_zero hn (Nat.ne_of_gt (by positivity))
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n * 2 ^ k) 2, Nat.bit0_bits _ hne, ih,
      List.replicate_succ, List.cons_append]

/-- Left shift (`n * 2 ^ k`) for binary `n` and unary `k` in strict linear time. -/
theorem shiftLeftNat :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 * 2 ^ p.2) (encProd encNat encUnary) encNat 1 1 := by
  have hc : ComputableInDegree (fun p : ℕ × ℕ => decide (p.1 = 0))
      (encProd encNat encUnary) encBool 1 1 :=
    (ComputableInDegree.natIsZero.comp (ComputableInDegree.fst encNat encUnary)).mono
      (d' := 1) (e' := 1) (by decide) (by decide)
  have hrep : ComputableInDegree (fun k : ℕ => List.replicate k false) encUnary encBits 1 1 :=
    ComputableInDegree.of_transducer (constBitT false) fun k => by
      rw [encBits_apply, encUnary_apply, run_constBitT, List.length_replicate]
  let encPos := (Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.1 = 0) = false).trans
    (encProd encNat encUnary)
  have hpos_rep : ComputableInDegree (fun q : {p : ℕ × ℕ // decide (p.1 = 0) = false} =>
      List.replicate q.val.2 false) encPos encBits 1 1 :=
    (hrep.comp ((ComputableInDegree.snd encNat encUnary).restrict _)).mono
      (d' := 1) (e' := 1) (by decide) (by decide)
  have hpos_x : ComputableInDegree (fun q : {p : ℕ × ℕ // decide (p.1 = 0) = false} => q.val.1)
      encPos encNat 1 1 :=
    (ComputableInDegree.fst encNat encUnary).restrict _
  have hpos : ComputableInDegree ((fun p : ℕ × ℕ => p.1 * 2 ^ p.2) ∘ Subtype.val)
      encPos encNat 1 1 :=
    (hpos_rep.append hpos_x fun q => by
      have hne : q.val.1 ≠ 0 := by
        have hq := q.property
        simp only [decide_eq_false_iff_not] at hq
        exact hq
      rw [Function.comp_apply, encNat_apply, encBits_apply, encNat_apply,
        bits_mul_two_pow hne]).mono (d' := 1) (e' := 1) (by decide) (by decide)
  have hzero : ComputableInDegree ((fun _ : ℕ × ℕ => (0 : ℕ)) ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.1 = 0) = true).trans
        (encProd encNat encUnary)) encNat 1 0 :=
    (ComputableInDegree.const 0).restrict _
  have hite := (hc.ite hzero hpos).mono (d' := 1) (e' := 1) (by decide) (by decide)
  exact hite.of_enc_eq fun p => by
    by_cases hp : p.1 = 0 <;> simp only [hp, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, Nat.zero_mul]

/-- Binary `Nat.testBit` in strict linear time: checks `b < |a.bits|` via linear-time binary
bit-length `lengthNat` before converting `b` to unary via `natToUnary_of_le` on the `b < |a.bits|`
branch and indexing into `a.bits` with `bitsDrop` and `headD`. -/
theorem natTestBit :
    ComputableInDegree (fun p : ℕ × ℕ => p.1.testBit p.2) (encProd encNat encNat) encBool 1 1 := by
  have hlenNat : ComputableInDegree (fun l : List Bool => l.length) encBits encNat 1 1 :=
    ComputableInO.lengthNat.computableInDegree DegreeBounded.self DegreeBounded.self le_rfl
  have hbitsA : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits)
      (encProd encNat encNat) encBits 1 1 :=
    (ComputableInDegree.fst encNat encNat).of_enc_eq fun _ => rfl
  have hlenA : ComputableInDegree (fun p : ℕ × ℕ => p.1.bits.length)
      (encProd encNat encNat) encNat 1 1 :=
    (hlenNat.comp hbitsA).mono (d' := 1) (e' := 1) (by decide) (by decide)
  have hc : ComputableInDegree (fun p : ℕ × ℕ => decide (p.2 < p.1.bits.length))
      (encProd encNat encNat) encBool 1 1 :=
    (ComputableInDegree.natLt.comp ((ComputableInDegree.snd encNat encNat).prod hlenA)).mono
      (d' := 1) (e' := 1) (by decide) (by decide)
  let S := {p : ℕ × ℕ // decide (p.2 < p.1.bits.length) = true}
  let encS : S ↪ List Bool :=
    (Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.2 < p.1.bits.length) = true).trans
      (encProd encNat encNat)
  have hb_unary : ComputableInDegree (fun q : S => q.val.2) encS encUnary 1 1 :=
    natToUnary_of_le (C := 1) ((ComputableInDegree.snd encNat encNat).restrict _) fun q => by
      have hlt : q.val.2 < q.val.1.bits.length := of_decide_eq_true q.property
      have hlen : q.val.1.bits.length ≤ (encProd encNat encNat q.val).length := by
        enc_len [encNat_apply]
      change q.val.2 ≤ 1 * (encProd encNat encNat q.val).length + 1
      omega
  have hthen : ComputableInDegree
      ((fun p : ℕ × ℕ => (p.1.bits.drop p.2).headD false) ∘ Subtype.val) encS encBool 1 1 := by
    have hdrop : ComputableInDegree (fun q : S => q.val.1.bits.drop q.val.2) encS encBits 1 1 :=
      (ComputableInDegree.bitsDrop.comp ((hbitsA.restrict _).prod hb_unary)).mono
        (d' := 1) (e' := 1) (by decide) (by decide)
    exact (((ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).comp hdrop).mono
      (d' := 1) (e' := 1) (by decide) (by decide)).of_enc_eq fun _ => rfl
  have helse : ComputableInDegree ((fun _ : ℕ × ℕ => false) ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : ℕ × ℕ => decide (p.2 < p.1.bits.length) = false).trans
        (encProd encNat encNat)) encBool 1 0 :=
    (ComputableInDegree.const false).restrict _
  have hite := (hc.ite hthen helse).mono (d' := 1) (e' := 1) (by decide) (by decide)
  refine hite.of_enc_eq fun ⟨a, b⟩ => ?_
  congr 1
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  change a.bits[b]?.getD false = _
  by_cases hlt : b < a.bits.length
  · rw [decide_eq_true hlt, ite_eq_left rfl, List.headD_eq_head?_getD, List.head?_drop]
  · rw [decide_eq_false hlt, ite_eq_right (by decide),
      List.getElem?_eq_none (Nat.not_lt.mp hlt), Option.getD_none]

end Turing.MultiTapeTM.ComputableInDegree
