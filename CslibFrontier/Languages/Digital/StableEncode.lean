/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.TruthTable

/-!
# Encoding the values of a list of stable signals

A truth table over a list `S` of stable signals (`Cslib.Digital.Netlist.truthTable`) is indexed
by assignment numbers: bit `p` of the number is the value of `S[p]`
(`Cslib.Digital.Netlist.stableAssign`). `Cslib.Digital.encode S f` is the number of the values
`f` of `S`, so that a cycle's stable signals are read off the table
(`Cslib.Digital.stableAssign_encode`).
`Cslib.Digital.bitMask` is the bit mask of a list of signals, as supports are written.
-/

@[expose] public section

namespace Cslib.Digital

open Cslib.Digital.Netlist

/-- The bit mask of a list of signals. -/
def bitMask (l : List ℕ) : ℕ := l.foldr (fun k acc => acc ||| 2 ^ k) 0

theorem testBit_bitMask (l : List ℕ) (i : ℕ) : (bitMask l).testBit i = decide (i ∈ l) := by
  induction l with
  | nil => simp [bitMask]
  | cons k l ih =>
    simp only [bitMask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, ih, Nat.testBit_two_pow]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, Ne.symm h]

/-- The assignment number of the values `f` of the variables `l`: bit `p` is `f l[p]`. -/
def encode : List ℕ → (ℕ → Bool) → ℕ
  | [], _ => 0
  | k :: l, f => Nat.bit (f k) (encode l f)

theorem encode_lt (l : List ℕ) (f : ℕ → Bool) : encode l f < 2 ^ l.length := by
  induction l with
  | nil => simp [encode]
  | cons k l ih =>
    have : (f k).toNat ≤ 1 := Bool.toNat_le _
    simp only [encode, List.length_cons, Nat.pow_succ, Nat.bit_val]
    omega

private theorem testBit_encode_cons (k : ℕ) (l : List ℕ) (f : ℕ → Bool) (p : ℕ) :
    (encode (k :: l) f).testBit p = if p = 0 then f k else (encode l f).testBit (p - 1) := by
  rcases p with _ | p
  · simp only [encode, Nat.testBit_bit_zero, ite_true]
  · simp [encode, Nat.testBit_bit_succ]

/-- **The assignment of an encoding**: a variable gets its value under `f`, another signal the
valuation `c`. -/
theorem stableAssign_encode (c f : ℕ → Bool) (k : ℕ) :
    ∀ l : List ℕ, stableAssign l c (encode l f) k = if k ∈ l then f k else c k
  | [] => by simp [stableAssign]
  | j :: l => by
    have ih := stableAssign_encode c f k l
    unfold stableAssign at ih ⊢
    simp only [List.idxOf?, List.findIdx?_cons] at ih ⊢
    by_cases hjk : j = k
    · subst hjk
      simp [testBit_encode_cons, -Nat.testBit_zero]
    · have hb : (j == k) = false := by simpa using hjk
      simp only [hb, Bool.false_eq_true, ite_false, List.mem_cons, Ne.symm hjk, false_or]
      rcases h : List.findIdx? (fun x => x == k) l with _ | p
      · simp only [h, Option.map_none] at ih ⊢
        exact ih
      · simp only [h, Option.map_some] at ih ⊢
        rw [testBit_encode_cons]
        simpa only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using ih

/-! Clients. -/

/-- The values `true, false, true` of the signals `[3, 5, 7]` are assignment number `0b101`. -/
private example : encode [3, 5, 7] (fun k => k != 5) = 5 := by decide

/-- The bit mask of the signals `[0, 2]`. -/
private example : bitMask [0, 2] = 5 := by decide

/-- Reading the encoding back: signal `5` gets its value, signal `4` (not encoded) the default. -/
private example (c f : ℕ → Bool) :
    stableAssign [3, 5] c (encode [3, 5] f) 5 = f 5 ∧
      stableAssign [3, 5] c (encode [3, 5] f) 4 = c 4 := by
  simp [stableAssign_encode]

end Cslib.Digital
