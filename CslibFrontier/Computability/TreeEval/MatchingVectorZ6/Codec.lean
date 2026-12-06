/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint-union binary tape codec for `ZMod 6` catalytic registers

Encodes a `(D + c₃)`-bit binary tape register `BitString (D + c₃)` losslessly into a `D`-coordinate
`ZMod 6` register `Fin D → ZMod 6` together with a small auxiliary block index and `1`-bit tail
flag, provided `2 ^ c₃ % 3 ^ D ≤ 2 ^ c₃ / 3 ^ D`.

The lower `D` bits supply the `mod 2` CRT channel directly, while the upper `c₃` bits (read via
`Cslib.BitString.equivFin`) are partitioned into `q = 2 ^ c₃ / 3 ^ D` full blocks of size `3 ^ D`
plus a tail of `rem = 2 ^ c₃ % 3 ^ D ≤ q` words. Non-tail words store `n % 3 ^ D` in the `mod 3`
trits and `n / 3 ^ D` in `block`; tail words store `0` in the `mod 3` trits, `n - q * 3 ^ D < q` in
`block`, and set `inTail = true`. Because `block < q` unconditionally, any intermediate `ZMod 6`
register state satisfies `block * 3 ^ D + tritsNat R' < q * 3 ^ D ≤ 2 ^ c₃` (`tail_no_overflow`),
and for `1 ≤ D` the auxiliary state `(block, inTail)` has strictly fewer states than the
`(D + c₃)`-bit word by at least a factor of `2 ^ (D - 1) * 3 ^ D ≥ 3` (`card_aux_mul_le`,
`card_aux_lt_card_word`), ruling out trivial bypass of `ZMod 6` register restoration by pigeonhole.

## Main definitions

* `Cslib.TreeEval.MVZ6.Reg`: a `D`-coordinate `ZMod 6` catalytic register.
* `Cslib.TreeEval.MVZ6.RegState`: a `ZMod 6` register paired with its auxiliary block index and
  tail bit.
* `Cslib.TreeEval.MVZ6.tritsNat`: base-`3` unsigned value of the `mod 3` channel of a register.
* `Cslib.TreeEval.MVZ6.enterReg`, `Cslib.TreeEval.MVZ6.exitReg`: the disjoint-union binary tape
  encoder and decoder.

## Main results

* `Cslib.TreeEval.MVZ6.tritsNat_lt`: `tritsNat R < 3 ^ D`.
* `Cslib.TreeEval.MVZ6.tail_no_overflow`: zero intermediate binary overflow across all words,
  including tail words.
* `Cslib.TreeEval.MVZ6.exitReg_enterReg`: bit-exact roundtrip restoration on every `(D + c₃)`-bit
  word.
* `Cslib.TreeEval.MVZ6.card_aux_mul_le`, `Cslib.TreeEval.MVZ6.card_aux_lt_card_word`: pigeonhole
  compression bounds ruling out auxiliary-state bypass for `1 ≤ D`.
-/

public section

namespace Cslib.TreeEval.MVZ6

/-- A `D`-coordinate catalytic register over `ZMod 6`. -/
abbrev Reg (D : ℕ) : Type := Fin D → ZMod 6

/-- Encoded binary tape register: a `ZMod 6` register plus auxiliary block index and tail bit. -/
structure RegState (D c₃ : ℕ) where
  /-- The `D`-coordinate `ZMod 6` catalytic register. -/
  reg : Reg D
  /-- Quotient block index in `Fin (2 ^ c₃ / 3 ^ D)`. -/
  block : Fin (2 ^ c₃ / 3 ^ D)
  /-- Whether the original upper `c₃`-bit word lay in the tail `[q * 3 ^ D, 2 ^ c₃)`. -/
  inTail : Bool

/-- Base-`3` value of the `mod 3` CRT channel of a `ZMod 6` register. -/
@[expose] def tritsNat {D : ℕ} (R : Reg D) : ℕ :=
  ∑ j : Fin D, ((R j).val % 3) * 3 ^ j.val

/-- The base-`3` trit value of any `D`-coordinate register is strictly less than `3 ^ D`. -/
theorem tritsNat_lt {D : ℕ} (R : Reg D) : tritsNat R < 3 ^ D := by
  induction D with
  | zero => simp [tritsNat]
  | succ D ih =>
    rw [tritsNat, Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : (∑ j : Fin D, ((R j.castSucc).val % 3) * 3 ^ j.val) < 3 ^ D :=
      ih (fun j => R j.castSucc)
    have h2 : (R (Fin.last D)).val % 3 ≤ 2 := by omega
    have h3 : ((R (Fin.last D)).val % 3) * 3 ^ D ≤ 2 * 3 ^ D := Nat.mul_le_mul_right _ h2
    omega

/-- Reassembling the `D` base-`3` digits of `m < 3 ^ D` recovers `m`. -/
private theorem trits_roundtrip (D m : ℕ) (hm : m < 3 ^ D) :
    ∑ j : Fin D, (m / 3 ^ j.val % 3) * 3 ^ j.val = m := by
  induction D generalizing m with
  | zero => simp_all
  | succ D ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlo : m % 3 ^ D < 3 ^ D := Nat.mod_lt m (by positivity)
    have hsum : ∑ j : Fin D, (m / 3 ^ j.val % 3) * 3 ^ j.val =
        ∑ j : Fin D, ((m % 3 ^ D) / 3 ^ j.val % 3) * 3 ^ j.val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hdvd : 3 ^ D = 3 ^ j.val * (3 * 3 ^ (D - j.val - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      have hdiv : m = 3 ^ j.val * ((m / 3 ^ D) * (3 * 3 ^ (D - j.val - 1))) + m % 3 ^ D := by
        calc m = (m / 3 ^ D) * 3 ^ D + m % 3 ^ D := (Nat.div_add_mod' m (3 ^ D)).symm
          _ = (m / 3 ^ D) * (3 ^ j.val * (3 * 3 ^ (D - j.val - 1))) + m % 3 ^ D := by rw [hdvd]
          _ = 3 ^ j.val * ((m / 3 ^ D) * (3 * 3 ^ (D - j.val - 1))) + m % 3 ^ D := by ring
      have hmul3 : (m / 3 ^ D) * (3 * 3 ^ (D - j.val - 1)) =
          3 * ((m / 3 ^ D) * 3 ^ (D - j.val - 1)) := by ring
      conv_lhs => rw [hdiv, Nat.mul_add_div (by positivity : 0 < 3 ^ j.val), hmul3]
      exact Nat.mul_add_mod 3 ((m / 3 ^ D) * 3 ^ (D - j.val - 1)) (m % 3 ^ D / 3 ^ j.val)
    rw [hsum, ih (m % 3 ^ D) hlo]
    have hhi : m / 3 ^ D < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hm
    rw [Nat.mod_eq_of_lt hhi, Nat.add_comm, mul_comm, Nat.div_add_mod]

private theorem crt_z6_bit_dec (b : Bool) (t : ℕ) (ht : t < 3) :
    decide ((3 * (if b then (1 : ZMod 6) else 0) + 4 * (t : ZMod 6)).val % 2 = 1) = b := by
  cases b <;> rcases t with _ | _ | _ | _ <;> first | decide | omega

private theorem crt_z6_trit (b : Bool) (t : ℕ) (ht : t < 3) :
    (3 * (if b then (1 : ZMod 6) else 0) + 4 * (t : ZMod 6)).val % 3 = t := by
  cases b <;> rcases t with _ | _ | _ | _ <;> first | decide | omega

/-- Disjoint-union encoder from a `(D + c₃)`-bit tape word into `RegState D c₃`. -/
@[expose] def enterReg (D c₃ : ℕ) (hTail : 2 ^ c₃ % 3 ^ D ≤ 2 ^ c₃ / 3 ^ D)
    (w : BitString (D + c₃)) : RegState D c₃ :=
  let B := 3 ^ D
  let qB := (2 ^ c₃ / B) * B
  let n : ℕ := (BitString.equivFin c₃ (fun i : Fin c₃ => w (Fin.natAdd D i))).val
  let tl := decide (qB ≤ n)
  let m := if qB ≤ n then (n - qB) * B else n
  have hB : 0 < B := by positivity
  have hn : n < 2 ^ c₃ := (BitString.equivFin c₃ _).isLt
  have hTailB : 2 ^ c₃ % B ≤ 2 ^ c₃ / B := hTail
  have hq : m / B < 2 ^ c₃ / B := by
    dsimp only [m]
    split_ifs with h
    · rw [Nat.mul_div_left _ hB]
      have hrem : 2 ^ c₃ = qB + 2 ^ c₃ % B := by
        dsimp only [qB]
        rw [mul_comm]
        exact (Nat.div_add_mod (2 ^ c₃) B).symm
      omega
    · rw [Nat.div_lt_iff_lt_mul hB]
      exact lt_of_not_ge h
  { reg := fun j =>
      3 * (if w (Fin.castAdd c₃ j) then (1 : ZMod 6) else 0) +
        4 * (((m % B) / 3 ^ j.val % 3 : ℕ) : ZMod 6)
    block := ⟨m / B, hq⟩
    inTail := tl }

/-- Disjoint-union decoder from a `ZMod 6` register and auxiliary state back to a binary word. -/
@[expose] def exitReg (D c₃ : ℕ) (R : Reg D) (block : Fin (2 ^ c₃ / 3 ^ D))
    (inTail : Bool) : BitString (D + c₃) :=
  let B := 3 ^ D
  let qB := (2 ^ c₃ / B) * B
  let m := block.val * B + tritsNat R
  Fin.addCases (fun j => decide ((R j).val % 2 = 1))
    (fun i => (if inTail then qB + m / B else m).testBit i.val)

/-- Zero intermediate binary overflow during catalytic computation for all words (including tails):
any intermediate register `R'` paired with `block` stays strictly below `(2 ^ c₃ / 3 ^ D) * 3 ^ D`.
-/
theorem tail_no_overflow {D c₃ : ℕ} (block : Fin (2 ^ c₃ / 3 ^ D)) (R' : Reg D) :
    block.val * 3 ^ D + tritsNat R' < (2 ^ c₃ / 3 ^ D) * 3 ^ D ∧
      (2 ^ c₃ / 3 ^ D) * 3 ^ D ≤ 2 ^ c₃ := by
  have hR : tritsNat R' < 3 ^ D := tritsNat_lt R'
  have hq : block.val + 1 ≤ 2 ^ c₃ / 3 ^ D := block.isLt
  constructor
  · calc block.val * 3 ^ D + tritsNat R'
        < block.val * 3 ^ D + 3 ^ D := by omega
      _ = (block.val + 1) * 3 ^ D := by ring
      _ ≤ (2 ^ c₃ / 3 ^ D) * 3 ^ D := Nat.mul_le_mul_right _ hq
  · rw [mul_comm]
    exact Nat.mul_div_le (2 ^ c₃) (3 ^ D)

/-- **Exact bit-for-bit codec roundtrip:** decoding the output of `enterReg` recovers every
`(D + c₃)`-bit word identically. -/
theorem exitReg_enterReg (D c₃ : ℕ) (hTail : 2 ^ c₃ % 3 ^ D ≤ 2 ^ c₃ / 3 ^ D)
    (w : BitString (D + c₃)) :
    let st := enterReg D c₃ hTail w
    exitReg D c₃ st.reg st.block st.inTail = w := by
  unfold enterReg exitReg
  dsimp only
  set B := 3 ^ D
  set qB := (2 ^ c₃ / B) * B
  set n : ℕ := (BitString.equivFin c₃ (fun i : Fin c₃ => w (Fin.natAdd D i))).val
  set m := if qB ≤ n then (n - qB) * B else n
  have hB : 0 < B := by positivity
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro j
    rw [Fin.addCases_left]
    exact crt_z6_bit_dec _ _ (Nat.mod_lt _ (by decide))
  · intro i
    rw [Fin.addCases_right]
    have htrits : tritsNat (fun j : Fin D =>
        3 * (if w (Fin.castAdd c₃ j) then (1 : ZMod 6) else 0) +
        4 * (((m % B) / 3 ^ j.val % 3 : ℕ) : ZMod 6)) = m % B := by
      unfold tritsNat
      have hterm : ∀ j : Fin D,
          ((3 * (if w (Fin.castAdd c₃ j) then (1 : ZMod 6) else 0) +
            4 * (((m % B) / 3 ^ j.val % 3 : ℕ) : ZMod 6)).val % 3) =
          (m % B) / 3 ^ j.val % 3 := fun j =>
        crt_z6_trit _ _ (Nat.mod_lt _ (by decide))
      simp_rw [hterm]
      exact trits_roundtrip D (m % B) (Nat.mod_lt m hB)
    have hm_eq : m / B * B + m % B = m := by
      rw [mul_comm]
      exact Nat.div_add_mod m B
    have hrec : (if decide (qB ≤ n) = true then qB + m / B else m) = n := by
      by_cases h : qB ≤ n
      · rw [decide_eq_true h]
        simp only [m, h, ↓reduceIte, Nat.mul_div_left _ hB]
        omega
      · rw [decide_eq_false h]
        simp only [m, h, Bool.false_eq_true, ↓reduceIte]
    rw [htrits, hm_eq, hrec]
    exact BitString.testBit_equivFin (fun t : Fin c₃ => w (Fin.natAdd D t)) i

/-- **Pigeonhole compression bound:** the auxiliary state `(block, inTail)` is smaller than the
`(D + c₃)`-bit tape word space by at least a factor of `2 ^ (D - 1) * 3 ^ D` for `1 ≤ D`. -/
theorem card_aux_mul_le (D c₃ : ℕ) (hD : 1 ≤ D) :
    Fintype.card (Fin (2 ^ c₃ / 3 ^ D) × Bool) * (2 ^ (D - 1) * 3 ^ D) ≤
      Fintype.card (BitString (D + c₃)) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, BitString.card, pow_add]
  have h2D : 2 * 2 ^ (D - 1) = 2 ^ D := by
    rw [← pow_succ', Nat.sub_add_cancel hD]
  calc (2 ^ c₃ / 3 ^ D * 2) * (2 ^ (D - 1) * 3 ^ D)
      = (2 * 2 ^ (D - 1)) * (3 ^ D * (2 ^ c₃ / 3 ^ D)) := by ring
    _ = 2 ^ D * (3 ^ D * (2 ^ c₃ / 3 ^ D)) := by rw [h2D]
    _ ≤ 2 ^ D * 2 ^ c₃ := Nat.mul_le_mul_left _ (Nat.mul_div_le (2 ^ c₃) (3 ^ D))

/-- **No auxiliary-state bypass:** for `1 ≤ D`, `Fin (2 ^ c₃ / 3 ^ D) × Bool` has strictly fewer
states than `BitString (D + c₃)`, so restoring `w` cannot ignore `Reg D`. -/
theorem card_aux_lt_card_word (D c₃ : ℕ) (hD : 1 ≤ D) :
    Fintype.card (Fin (2 ^ c₃ / 3 ^ D) × Bool) < Fintype.card (BitString (D + c₃)) := by
  have hmul := card_aux_mul_le D c₃ hD
  have hfac : 3 ≤ 2 ^ (D - 1) * 3 ^ D := by
    have h1 : 1 ≤ 2 ^ (D - 1) := Nat.one_le_two_pow
    have h3 : 3 ≤ 3 ^ D := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ D := Nat.pow_le_pow_right (by decide) hD
    simpa only [one_mul] using Nat.mul_le_mul h1 h3
  have hpos : 0 < Fintype.card (BitString (D + c₃)) := by
    rw [BitString.card]
    positivity
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin (2 ^ c₃ / 3 ^ D) × Bool)) with h0 | ha
  · omega
  · have h3 : Fintype.card (Fin (2 ^ c₃ / 3 ^ D) × Bool) * 3 ≤
        Fintype.card (Fin (2 ^ c₃ / 3 ^ D) × Bool) * (2 ^ (D - 1) * 3 ^ D) :=
      Nat.mul_le_mul_left _ hfac
    omega

end Cslib.TreeEval.MVZ6
