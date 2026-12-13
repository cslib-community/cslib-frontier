/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.Basic
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
import CslibFrontier.Tactic.FirstOrder
import Mathlib.Tactic.Linarith

/-!
# Native arithmetic and decoding on fixed-length radix words

The radix is a source element, but a word may represent a value much larger than the source
universe. Native PLUS and TIMES check only individual digit equations. Bounded digits and
zero initial and final carries make these equations exact rather than modular. A source element is
decoded by exact scalar quotient equations with a zero final quotient; every intermediate scalar is
at most the original element, so decoding works even when the universe size is not a power of two.

## Main definitions

* `Cslib.Logic.FO.Ordered.mulEq`: apply native TIMES to arbitrary terms.
* `Cslib.Logic.FO.Ordered.Radix.digits`: bound every digit by the radix.
* `Cslib.Logic.FO.Ordered.Radix.cell`, `Cslib.Logic.FO.Ordered.Radix.affine`: one affine digit
  equation, and multiplying one word by a digit and adding another word.
* `Cslib.Logic.FO.Ordered.Radix.quotientEq`, `Cslib.Logic.FO.Ordered.Radix.decode`: one scalar
  quotient equation and decoding a source element into a fixed-length word.

## Main results

* `Cslib.Logic.FO.Ordered.Radix.realize_affine`: exact ordinary arithmetic, provided
  the radix is at least two and its cube fits in the source universe.
* `Cslib.Logic.FO.Ordered.Radix.realize_decode`: exact bounded-digit decoding semantics.
* `Cslib.Logic.FO.Ordered.Radix.exists_word`: every value below the word capacity has witnesses.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999], Exercise 1.33(3) and Theorem 1.17(1): the
  digit construction implements the suggested arithmetic with the native arithmetic of the
  theorem.
-/

public section

namespace Cslib.Logic.FO.Ordered

open FirstOrder Language Structure

/-- Apply native TIMES to three arbitrary terms. -/
noncomputable def mulEq (L : Language) {α : Type*} (x y z : (language L).Term α) :
    (language L).Formula α := (multiplication L).subst ![x, y, z]

/-- `mulEq L x y z` holds iff the product of `x` and `y` equals `z`. -/
@[simp, fo_realize]
theorem realize_mulEq {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {α : Type*} (x y z : (language L).Term α) (v : α → Fin n) :
    (mulEq L x y z).Realize v ↔ (x.realize v).val * (y.realize v).val = (z.realize v).val := by
  fo_simp [mulEq]

namespace Radix

variable (L : Language)

/-- Every word digit is strictly below the radix. -/
noncomputable def digits {α : Type*} {d : ℕ} (B : (language L).Term α)
    (x : Fin d → (language L).Term α) : (language L).Formula α :=
  Formula.iInf fun i => (le L B (x i)).not

/-- One exact affine digit equation, with all its scalar intermediate values checked. -/
noncomputable def cell {α : Type*} (B a b y c z c' : (language L).Term α) :
    (language L).Formula α := Formula.iExs (Fin 4)
  (mulEq L (a.relabel Sum.inl) (b.relabel Sum.inl) (.var (.inr 0)) ⊓
   addEq L (.var (.inr 0)) (y.relabel Sum.inl) (.var (.inr 1)) ⊓
   addEq L (.var (.inr 1)) (c.relabel Sum.inl) (.var (.inr 2)) ⊓
   mulEq L (B.relabel Sum.inl) (c'.relabel Sum.inl) (.var (.inr 3)) ⊓
   addEq L (z.relabel Sum.inl) (.var (.inr 3)) (.var (.inr 2)))

/-- Multiply a word by a coefficient at most the radix and add another word, rejecting
final overflow. Allowing the radix itself as coefficient also provides exact word shifts. -/
noncomputable def affine {α : Type*} {d : ℕ} (B b : (language L).Term α)
    (x y z : Fin d → (language L).Term α) : (language L).Formula α :=
  le L b B ⊓ digits L B x ⊓ digits L B y ⊓ digits L B z ⊓
  Formula.iExs (Fin (d + 1))
    ((Term.var (.inr 0)).equal (zero L) ⊓
     (Term.var (.inr (Fin.last d))).equal (zero L) ⊓
     (Formula.iInf fun i => le L (.var (.inr i)) (B.relabel Sum.inl)) ⊓
     Formula.iInf fun i : Fin d =>
       cell L (B.relabel Sum.inl) ((x i).relabel Sum.inl) (b.relabel Sum.inl)
         ((y i).relabel Sum.inl) (.var (.inr i.castSucc))
         ((z i).relabel Sum.inl) (.var (.inr i.succ)))

variable {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)] {α : Type*}

/-- `digits L B x` holds iff every digit `x i` is strictly less than `B`. -/
@[simp, fo_realize]
theorem realize_digits {d : ℕ} (B : (language L).Term α)
    (x : Fin d → (language L).Term α) (v : α → Fin n) :
    (digits L B x).Realize v ↔ ∀ i, (x i |>.realize v).val < (B.realize v).val := by
  simp [digits, not_le]

/-- `cell L B a b y c z c'` holds iff `a * b + y + c = z + B * c'` and `a * b + y + c < n`. -/
@[fo_realize]
theorem realize_cell (B a b y c z c' : (language L).Term α) (v : α → Fin n) :
    (cell L B a b y c z c').Realize v ↔
      (a.realize v).val * (b.realize v).val + (y.realize v).val + (c.realize v).val =
        (z.realize v).val + (B.realize v).val * (c'.realize v).val ∧
      (a.realize v).val * (b.realize v).val + (y.realize v).val + (c.realize v).val < n := by
  fo_simp [cell, and_assoc]
  constructor
  · rintro ⟨u, hp, ht, hs, hu, he⟩
    have := (u 2).isLt
    constructor <;> lia
  · rintro ⟨he, hs⟩
    refine ⟨![⟨(a.realize v).val * (b.realize v).val, by lia⟩,
      ⟨(a.realize v).val * (b.realize v).val + (y.realize v).val, by lia⟩,
      ⟨_, hs⟩, ⟨(B.realize v).val * (c'.realize v).val, by lia⟩],
      rfl, rfl, rfl, rfl, ?_⟩
    exact he.symm

/-- When the radix `B` is at least two and `B ^ 3` fits in the universe, `affine L B b x y z`
holds exactly when `b ≤ B`, the words `x`, `y` and `z` have digits below `B`, and their values
satisfy `b x + y = z`. -/
@[fo_realize]
theorem realize_affine {d : ℕ} (B b : (language L).Term α)
    (x y z : Fin d → (language L).Term α) (v : α → Fin n)
    (hB : 1 < (B.realize v).val) (hBn : (B.realize v).val ^ 3 < n) :
    (affine L B b x y z).Realize v ↔
      (b.realize v).val ≤ (B.realize v).val ∧
      (∀ i, ((x i).realize v).val < (B.realize v).val) ∧
      (∀ i, ((y i).realize v).val < (B.realize v).val) ∧
      (∀ i, ((z i).realize v).val < (B.realize v).val) ∧
      (b.realize v).val * Nat.ofDigits (B.realize v).val
          (List.ofFn fun i => ((x i).realize v).val) +
        Nat.ofDigits (B.realize v).val (List.ofFn fun i => ((y i).realize v).val) =
        Nat.ofDigits (B.realize v).val (List.ofFn fun i => ((z i).realize v).val) := by
  fo_simp [affine, Fin.ext_iff, Fin.le_def, and_assoc]
  constructor
  · rintro ⟨hb, hx, hy, hz, c, hc0, hce, hc, hstep⟩
    refine ⟨hb, hx, hy, hz, ?_⟩
    simpa only [Nat.add_zero] using
      (Nat.radix_affine_carries_iff hB hb (Nat.zero_le _)
        _ _ _ hx hy hz).mp
        ⟨fun i => (c i).val, hc0, hce, hc, fun i => (hstep i).1⟩
  · rintro ⟨hb, hx, hy, hz, he⟩
    obtain ⟨c, hc0, hce, hc, hstep⟩ :=
      (Nat.radix_affine_carries_iff hB hb (Nat.zero_le _)
        _ _ _ hx hy hz).mpr (by simpa only [Nat.add_zero] using he)
    refine ⟨hb, hx, hy, hz, (fun i => ⟨c i, lt_of_le_of_lt (hc i) (B.realize v).isLt⟩),
      hc0, hce, hc, fun i => ⟨hstep i, ?_⟩⟩
    have hxi := hx i
    have hyi := hy i
    have hci := hc i.castSucc
    have hp := Nat.mul_le_mul
      (show ((x i).realize v).val ≤ (B.realize v).val - 1 by lia)
      hb
    have hpred : (B.realize v).val - 1 + 1 = (B.realize v).val := by lia
    have hcube : (B.realize v).val * ((B.realize v).val + 1) ≤ (B.realize v).val ^ 3 := by
      calc
        _ ≤ (B.realize v).val * ((B.realize v).val * (B.realize v).val) :=
          Nat.mul_le_mul_left _ (by nlinarith)
        _ = _ := by ring
    nlinarith

/-- The exact quotient equation `x = r + B*q`; a remainder bound is supplied separately. -/
noncomputable def quotientEq (L : Language) {α : Type*}
    (B x q r : (language L).Term α) : (language L).Formula α :=
  Formula.iExs Unit
    (mulEq L (B.relabel Sum.inl) (q.relabel Sum.inl) (.var (.inr ())) ⊓
     addEq L (r.relabel Sum.inl) (.var (.inr ())) (x.relabel Sum.inl))

/-- Decode a scalar by exact quotient equations, including a zero final quotient. -/
noncomputable def decode (L : Language) {α : Type*} {d : ℕ}
    (B x : (language L).Term α) (w : Fin d → (language L).Term α) :
    (language L).Formula α := digits L B w ⊓ Formula.iExs (Fin (d + 1))
  ((Term.var (.inr 0)).equal (x.relabel Sum.inl) ⊓
   (Term.var (.inr (Fin.last d))).equal (zero L) ⊓
   Formula.iInf fun i : Fin d =>
     quotientEq L (B.relabel Sum.inl) (.var (.inr i.castSucc)) (.var (.inr i.succ))
       ((w i).relabel Sum.inl))

/-- `quotientEq L B x q r` holds iff `x = r + B * q`. -/
@[fo_realize]
theorem realize_quotientEq (B x q r : (language L).Term α) (v : α → Fin n) :
    (quotientEq L B x q r).Realize v ↔
      (x.realize v).val = (r.realize v).val + (B.realize v).val * (q.realize v).val := by
  fo_simp [quotientEq]
  refine ⟨fun ⟨_, _, _⟩ => by lia, fun he => ⟨fun _ => ⟨_, ?_⟩, rfl, he.symm⟩⟩
  have := (x.realize v).isLt
  lia

/-- When `1 ≤ B`, `decode L B x w` holds exactly when `w` is a radix-`B` word with the value of
`x`. -/
@[fo_realize]
theorem realize_decode {d : ℕ} (B x : (language L).Term α)
    (w : Fin d → (language L).Term α) (v : α → Fin n) (hB : 1 ≤ (B.realize v).val) :
    (decode L B x w).Realize v ↔
      (∀ i, ((w i).realize v).val < (B.realize v).val) ∧
      Nat.ofDigits (B.realize v).val (List.ofFn fun i => ((w i).realize v).val) =
        (x.realize v).val := by
  fo_simp [decode, Fin.ext_iff, and_assoc]
  refine ⟨fun ⟨hw, q, hq0, hqe, hs⟩ =>
    ⟨hw, (Nat.ofDigits_eq_of_quotients _ (fun i => (q i).val) hqe hs).trans hq0⟩, ?_⟩
  rintro ⟨hw, he⟩
  obtain ⟨q, hq0, hqe, hqb, hs⟩ := Nat.exists_radix_quotients hB
    (fun i => ((w i).realize v).val)
  exact ⟨hw, fun i => ⟨q i, ((hqb i).trans_eq he).trans_lt (x.realize v).isLt⟩,
    hq0.trans he, hqe, hs⟩

omit [Fact (2 ≤ n)] in
/-- Digit witnesses fit in the source universe even when the represented word does not. -/
theorem exists_word {d : ℕ} (B : Fin n) {z : ℕ} (hz : z < B.val ^ d) :
    ∃ w : Fin d → Fin n, (∀ i, (w i).val < B.val) ∧
      Nat.ofDigits B.val (List.ofFn fun i => (w i).val) = z := by
  obtain ⟨w, hw, he⟩ := Nat.exists_ofDigits_ofFn hz
  exact ⟨(fun i => ⟨w i, lt_trans (hw i) B.isLt⟩), hw, he⟩

omit [Fact (2 ≤ n)] in
/-- Evaluate a Horner recurrence on radix-`B` words whose final word is zero and whose initial
word agrees digitwise with `z`. -/
theorem ofDigits_eq_of_horner {d m B base : ℕ} {digits : Fin m → ℕ}
    {R : Fin (m + 1) → Fin d → Fin n} {z : Fin d → ℕ}
    (hw0 : ∀ j, (R 0 j).val = z j) (hwe : ∀ j, (R (Fin.last m) j).val = 0)
    (hr : ∀ i : Fin m,
      Nat.ofDigits B (List.ofFn fun j => (R i.castSucc j).val) =
        digits i + base * Nat.ofDigits B (List.ofFn fun j => (R i.succ j).val)) :
    Nat.ofDigits base (List.ofFn digits) = Nat.ofDigits B (List.ofFn z) :=
  (Nat.ofDigits_eq_of_quotients digits
    (fun i => Nat.ofDigits B (List.ofFn fun j => (R i j).val))
    (by simp [hwe]) hr).trans (by simp only [hw0])

omit [Fact (2 ≤ n)] in
/-- Two radix-`B` words with the same value agree digitwise. -/
theorem word_val_eq_of_ofDigits_eq {d B : ℕ} {u : Fin d → Fin n} {v : Fin d → ℕ}
    (hu : ∀ j, (u j).val < B) (hv : ∀ j, v j < B)
    (he : Nat.ofDigits B (List.ofFn fun j => (u j).val) = Nat.ofDigits B (List.ofFn v))
    (j : Fin d) : (u j).val = v j :=
  congrFun (Nat.ofDigits_ofFn_inj (x := fun j => (u j).val) hu hv he) j

omit [Fact (2 ≤ n)] in
/-- A radix-`B` word with value `0` is identically zero. -/
theorem word_val_eq_zero_of_ofDigits_eq_zero {d B : ℕ} {u : Fin d → Fin n}
    (hu : ∀ j, (u j).val < B)
    (he : Nat.ofDigits B (List.ofFn fun j => (u j).val) = 0) (j : Fin d) :
    (u j).val = 0 :=
  word_val_eq_of_ofDigits_eq hu (fun k => Nat.zero_lt_of_lt (hu k))
    (he.trans (by simp only [List.ofFn_const, Nat.ofDigits_replicate_zero])) j

end Radix
end Cslib.Logic.FO.Ordered
