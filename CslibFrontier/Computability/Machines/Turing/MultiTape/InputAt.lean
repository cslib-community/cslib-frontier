/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Computability.Machines.Turing.MultiTape.Configuration
public import CslibFrontier.Init

/-!
# Input-tape lookups and movement

Position `0` is the blank left end cell and position `q + 1` holds `x[q]`. The lookup is blank
exactly at `0` and beyond `x.length`. A bounded input head moves between the two end cells.

## Main definitions

* `Turing.inputAt`, `Turing.MultiTapeTM.inputSymbolAt`, `Turing.wordTape`: readings at
  natural-number, bounded, and 1-indexed integer positions.
* `Turing.moveInputPosNat`: `Turing.moveInputPos` on positions as natural numbers.

## Main results

* `Turing.inputAt_zero`, `Turing.inputAt_succ`: the lookup at the left end cell and at a data cell.
* `Turing.inputAt_eq_none_iff`, `Turing.inputAt_eq_some_iff`: when the lookup is blank, and which
  symbols it reads.
* `Turing.wordTape_nil`, `Turing.wordTape_zero`, `Turing.wordTape_at`, `Turing.wordTape_of_pos`,
  `Turing.wordTape_none`, `Turing.wordTape_eq_inputAt`, `Turing.wordTape_update_append`,
  `Turing.wordTape_update_append_nat`, `Turing.wordTape_take_erase`: 1-indexed integer tape view.
* `Turing.val_moveInputPos_eq_moveInputPosNat`: the natural-number movement agrees with
  the bounded movement.
* `Turing.MultiTapeTM.val_moveInputPos_neg`, `Turing.MultiTapeTM.val_moveInputPos_pos`: a move
  left or right stops at the corresponding end cell.
-/

public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*}

/-- The symbol at position `j` of an input tape holding `x`: positions `0` and `x.length + 1` are
the blank end cells, and position `j + 1` holds `x[j]`. -/
@[expose] def inputAt (x : List Symbol) (j : ℕ) : Option Symbol := if j = 0 then none else x[j - 1]?

theorem Cfg.inputSymbol_eq_inputAt {input : List Symbol} (cfg : Cfg k Symbol State input) :
    cfg.inputSymbol = inputAt input cfg.inputPos.val := by
  have hlt := cfg.inputPos.isLt
  by_cases h : cfg.inputPos.val = 0 ∨ cfg.inputPos.val = input.length + 1
  · rw [inputSymbol_eq_none_of_boundary h]
    rcases h with h | h <;> simp [inputAt, h]
  · push Not at h
    have hlt' : cfg.inputPos.val - 1 < input.length := by omega
    rw [inputSymbolInner (cfg.inputPos.val - 1) (by omega) hlt']
    simp [inputAt, h.1, List.getElem?_eq_getElem hlt']

variable (x : List Symbol)

/-- Position `0` is the blank left end cell. -/
@[simp]
theorem inputAt_zero : inputAt x 0 = none := rfl

/-- Position `q + 1` holds the `q`-th input symbol. -/
@[simp]
theorem inputAt_succ (q : ℕ) : inputAt x (q + 1) = x[q]? := rfl

/-- Read the input as a list with an initial blank and a blank default. -/
theorem inputAt_eq_getD (j : ℕ) : inputAt x j = (none :: x.map some).getD j none := by
  cases j with
  | zero => rfl
  | succ q =>
    rw [inputAt_succ, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases x[q]? <;> rfl

/-- The input tape is blank at the left end cell and beyond the input. -/
theorem inputAt_eq_none_iff (j : ℕ) : inputAt x j = none ↔ j = 0 ∨ x.length < j := by
  cases j with
  | zero => simp
  | succ q => simp only [inputAt_succ, List.getElem?_eq_none_iff]; omega

/-- The input tape holds `s` at `j` exactly when `j = q + 1` with `x[q] = s`. -/
theorem inputAt_eq_some_iff {s : Symbol} (j : ℕ) :
    inputAt x j = some s ↔ ∃ q, j = q + 1 ∧ x[q]? = some s := by
  cases j with
  | zero => simp
  | succ q => simp

/-- The input head position after a move `d` from position `j`, on an input of length `n`: the
head is clamped to `0, …, n + 1`. This is `Turing.moveInputPos` on positions as natural numbers. -/
@[expose] def moveInputPosNat (n j : ℕ) (d : SignType) : ℕ :=
  (min ((n : ℤ) + 1) (max 0 ((j : ℤ) + (d : ℤ)))).toNat

theorem val_moveInputPos_eq_moveInputPosNat {n : ℕ} (pos : Fin (n + 2)) (d : SignType) :
    (moveInputPos pos d).val = moveInputPosNat n pos.val d := by
  have h := val_moveInputPos_eq pos d
  simp only [moveInputPosNat]
  omega

/-- A position on the input tape is reached by one move only from a neighbouring position. -/
theorem le_add_one_of_moveInputPosNat_eq {n j j' : ℕ} {d : SignType} (hj' : j' < n + 2)
    (h : moveInputPosNat n j' d = j) : j - 1 ≤ j' ∧ j' ≤ j + 1 := by
  subst h
  rcases d with _ | _ | _ <;>
    simp only [moveInputPosNat, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
      SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;> omega

namespace MultiTapeTM

/-- The symbol at position `p` of the input tape holding `input`: blank at both ends. -/
@[expose] def inputSymbolAt (input : List Symbol) (p : Fin (input.length + 2)) :
    Option Symbol :=
  if p.val = 0 then none else input[p.val - 1]?

variable {input : List Symbol}

lemma inputSymbol_eq_inputSymbolAt (c : Cfg k Symbol State input) :
    c.inputSymbol = inputSymbolAt input c.inputPos :=
  c.inputSymbol_eq_inputAt

-- The two movement lemmas below are from crei:crei/tidy-universal @9cce4cc7,
-- previously vendored in `Plumbing/WhileInput`.

/-- A move to the left stops at the blank before the input. -/
@[simp] lemma val_moveInputPos_neg {n : ℕ} (p : Fin (n + 2)) :
    (moveInputPos p (-1)).val = p.val - 1 := by
  have := val_moveInputPos_eq p (-1)
  simp only [SignType.coe_neg, SignType.coe_one] at this
  omega

/-- A move to the right stops at the blank after the input. -/
@[simp] lemma val_moveInputPos_pos {n : ℕ} (p : Fin (n + 2)) :
    (moveInputPos p 1).val = min (p.val + 1) (n + 1) := by
  have := val_moveInputPos_eq p 1
  simp only [SignType.coe_one] at this
  omega

end MultiTapeTM

/-! ### 1-indexed integer tape view -/

/-- Representation of a list `w` on 1-indexed integer tape cells `[1, w.length]` (`none` elsewhere).
-/
@[expose] def wordTape {Symbol : Type*} (w : List Symbol) (z : ℤ) : Option Symbol :=
  if 1 ≤ z ∧ z ≤ w.length then w[(z - 1).toNat]? else none

/-- `wordTape []` is blank everywhere. -/
theorem wordTape_nil {Symbol : Type*} : wordTape ([] : List Symbol) = fun _ => none := by
  funext z
  simp only [wordTape, List.length_nil, Nat.cast_zero]
  rw [ite_eq_right_iff]
  intro h
  omega

/-- `wordTape w` is blank at cell `0`. -/
theorem wordTape_zero {Symbol : Type*} (w : List Symbol) : wordTape w 0 = none := by
  simp only [wordTape, show ¬ ((1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ w.length) by omega, ↓reduceIte]

/-- Reading `wordTape w` at 1-indexed position `1 + i` (`i < w.length`) returns `some w[i]`. -/
theorem wordTape_at {Symbol : Type*} {w : List Symbol} {i : ℕ} (hi : i < w.length) :
    wordTape w (1 + i : ℤ) = some w[i] := by
  have h1 : 1 ≤ (1 + (i : ℤ)) ∧ (1 + (i : ℤ)) ≤ (w.length : ℤ) := by omega
  have h2 : (1 + (i : ℤ) - 1).toNat = i := by omega
  simp only [wordTape, h1, h2, and_self, ↓reduceIte, List.getElem?_eq_getElem hi]

/-- Reading `wordTape w` at natural position `p` (`1 ≤ p ≤ w.length`) returns `some w[p - 1]`. -/
theorem wordTape_of_pos {Symbol : Type*} (w : List Symbol) {p : ℕ}
    (hp : 1 ≤ p) (hle : p ≤ w.length) :
    wordTape w (p : ℤ) = some (w[p - 1]'(by omega)) := by
  have hp_eq : (p : ℤ) = 1 + ((p - 1 : ℕ) : ℤ) := by omega
  rw [hp_eq, wordTape_at (w := w) (i := p - 1) (by omega)]

/-- Reading `wordTape w` outside `[1, w.length]` returns `none`. -/
theorem wordTape_none {Symbol : Type*} {w : List Symbol} {z : ℤ}
    (hz : ¬ (1 ≤ z ∧ z ≤ w.length)) :
    wordTape w z = none :=
  ite_eq_right_iff.mpr fun h => absurd h hz

/-- On nonnegative integer cells `p : ℕ`, `wordTape w p` agrees with `inputAt w p`. -/
theorem wordTape_eq_inputAt {Symbol : Type*} (w : List Symbol) (p : ℕ) :
    wordTape w (p : ℤ) = inputAt w p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Nat.cast_zero, wordTape_zero, inputAt_zero]
  · by_cases hple : p ≤ w.length
    · rw [wordTape_of_pos w (by omega) hple, inputAt, ite_eq_right hp0,
        List.getElem?_eq_getElem (by omega : p - 1 < w.length)]
    · rw [wordTape_none (by omega), inputAt, ite_eq_right hp0,
        List.getElem?_eq_none (by omega : w.length ≤ p - 1)]

/-- Appending `b` at position `1 + w.length` extends `wordTape w` to `wordTape (w ++ [b])`. -/
theorem wordTape_update_append {Symbol : Type*} (w : List Symbol) (b : Symbol) :
    Function.update (wordTape w) (1 + (w.length : ℤ)) (some b) = wordTape (w ++ [b]) := by
  funext z
  by_cases hz : z = 1 + (w.length : ℤ)
  · subst hz
    rw [Function.update_self,
      wordTape_at (w := w ++ [b]) (i := w.length)
        (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _),
      List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_singleton]
  · rw [Function.update_of_ne hz]
    simp only [wordTape, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    by_cases h1 : 1 ≤ z ∧ z ≤ (w.length : ℤ)
    · have h2 : 1 ≤ z ∧ z ≤ (w.length : ℤ) + 1 := ⟨h1.1, by omega⟩
      have hidx : (z - 1).toNat < w.length := by omega
      simp only [h1, h2, and_self, ↓reduceIte, List.getElem?_append_left hidx]
    · have h2 : ¬ (1 ≤ z ∧ z ≤ (w.length : ℤ) + 1) := by omega
      simp only [h1, h2, ↓reduceIte]

/-- Natural-index variant of `wordTape_update_append` for head position `(w.length + 1 : ℕ)`. -/
theorem wordTape_update_append_nat {Symbol : Type*} (w : List Symbol) (b : Symbol) :
    Function.update (wordTape w) ((w.length + 1 : ℕ) : ℤ) (some b) = wordTape (w ++ [b]) := by
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact wordTape_update_append w b

/-- Erasing cell `k + 1` of `wordTape (w.take (k + 1))` yields `wordTape (w.take k)`. -/
theorem wordTape_take_erase {Symbol : Type*} (w : List Symbol) {k : ℕ} :
    Function.update (wordTape (w.take (k + 1))) ((k + 1 : ℕ) : ℤ) none =
      wordTape (w.take k) := by
  by_cases hk : k < w.length
  · funext z
    by_cases hz : z = ((k + 1 : ℕ) : ℤ)
    · subst hz
      rw [Function.update_self, wordTape_none]
      simp only [List.length_take]
      omega
    · rw [Function.update_of_ne hz]
      by_cases h1 : 1 ≤ z ∧ z ≤ (k : ℤ)
      · have hlt1 : (z - 1).toNat < (w.take k).length := by
          simp only [List.length_take]
          omega
        have hlt2 : (z - 1).toNat < (w.take (k + 1)).length := by
          simp only [List.length_take]
          omega
        have h1z : z = 1 + ((z - 1).toNat : ℤ) := by omega
        rw [h1z, wordTape_at hlt1, wordTape_at hlt2, List.getElem_take, List.getElem_take]
      · have hlen1 : ¬ (1 ≤ z ∧ z ≤ ((w.take (k + 1)).length : ℤ)) := by
          simp only [List.length_take]
          omega
        have hlen2 : ¬ (1 ≤ z ∧ z ≤ ((w.take k).length : ℤ)) := by
          simp only [List.length_take]
          omega
        rw [wordTape_none hlen1, wordTape_none hlen2]
  · have hle : w.length ≤ k := by omega
    rw [List.take_of_length_le hle, List.take_of_length_le (Nat.le_succ_of_le hle)]
    have hnone : wordTape w ((k + 1 : ℕ) : ℤ) = none := wordTape_none (by omega)
    rw [← hnone, Function.update_eq_self]

end Turing
