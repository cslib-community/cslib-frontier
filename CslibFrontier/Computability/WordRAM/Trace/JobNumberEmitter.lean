/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobEmission
import CslibFrontier.Computability.Program.Contains
import CslibFrontier.Foundations.Data.Nat.Bits.Halving

/-!
# Emitting stored job numbers

The native loop reads a strided array in order. For each number it emits the bits
least significant first, each preceded by seven ones, followed by the marker `1110`.
The zero word has no digits and emits just the marker.

`numbers_emit` gives the exact emission, clock and frame. `numbersTicks_le` bounds
the clock by three steps per output bit plus the final two instructions.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer

/-- The digits of a word, least significant first, each after seven one bits. -/
def digitBits (n : ℕ) : List Bool := n.bits.flatMap fun b => List.replicate 7 true ++ [b]

/-- A word with its closing mark. -/
def numberBits (n : ℕ) : List Bool := digitBits n ++ [true, true, true, false]

/-- The words of an array in order. -/
def numbersBits (xs : List ℕ) : List Bool := xs.flatMap numberBits

/-- Register 0 holds the address of the next word, register 2 the address after the last
word and register `s` the distance between consecutive words. Registers 1 and 4 hold one
and zero. The block ends at its last label plus one. -/
def numbersCode (s : Fin 9) (pc : ℕ) : List (Instruction .exact 9) :=
  [.native (.branch (.lt 0 2) (pc + 2)), .native (.jump (pc + 22)),
   .native (.op (.load 5 0)),
   .native (.branch (.lt 4 5) (pc + 5)), .native (.jump (pc + 16)),
   .native (.op (.exactBin .and 3 5 1)),
   .appendBit 1, .appendBit 1, .appendBit 1, .appendBit 1, .appendBit 1, .appendBit 1,
   .appendBit 1, .appendBit 3,
   .native (.op (.exactBin .shiftRight 5 5 1)), .native (.jump (pc + 3)),
   .appendBit 1, .appendBit 1, .appendBit 1, .appendBit 4,
   .native (.op (.exactBin .add 0 0 s)), .native (.jump pc)]

private theorem emit_rep_true {w : ℕ} {p : List (Instruction .exact 9)} (a : Data 9)
    (h1 : a.regs 1 = true.toNat) :
    ∀ (k pc : ℕ), (∀ i < k, p[pc + i]? = some (.appendBit 1)) →
      Emission w p ⟨pc, a⟩ ⟨pc + k, a⟩ k ((List.replicate k true).map Command.bit)
  | 0, pc, _ => by simpa using Emission.nil (w := w) (p := p) ⟨pc, a⟩
  | k + 1, pc, h => by
    have h0 := Emission.bit (w := w) a 1 true (by simpa using h 0 (Nat.succ_pos k)) h1
    have hr := emit_rep_true (w := w) a h1 k (pc + 1) (fun i hi => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (Nat.succ_lt_succ hi))
    simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm 1] using h0.seq hr

private theorem digits_emit {w pc : ℕ} {s : Fin 9} {p : List (Instruction .exact 9)}
    (atCode : ∀ j : Fin (numbersCode s pc).length, p[pc + j.val]? = (numbersCode s pc)[j.val]?)
    (n : ℕ) (x : Data 9)
    (hv : x.regs 5 = n) (ho : x.regs 1 = 1) (hz : x.regs 4 = 0)
    (fit : Fits w n) :
    ∃ y, Emission w p ⟨pc + 3, x⟩ ⟨pc + 16, y⟩ (12 * n.bits.length + 2)
        ((digitBits n).map Command.bit) ∧
      y.mem = x.mem ∧ ∀ i : Fin 9, i ≠ 3 → i ≠ 5 → y.regs i = x.regs i := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hb := Emission.branch (w := w) x (.lt 4 5) (atCode ⟨3, by simp [numbersCode]⟩)
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · have halt := Emission.jump (w := w) x (atCode ⟨4, by simp [numbersCode]⟩)
      have run : Emission w p ⟨pc + 3, x⟩ ⟨pc + 4, x⟩ 1 [] := by simpa [hz, hv] using hb
      exact ⟨x, by simpa [digitBits] using run.seq halt, rfl, fun _ _ _ => rfl⟩
    · have one : Fits w 1 := fit.of_le pos
      let a := x.set 3 n.bodd.toNat
      let c := a.set 5 n.div2
      have low : n &&& 1 = n.bodd.toNat := by
        rw [Nat.and_one_is_mod, Nat.mod_two_of_bodd]
      have high : n >>> 1 = n.div2 := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.div2_val, pow_one]
      have ent : Emission w p ⟨pc + 3, x⟩ ⟨pc + 5, x⟩ 1 [] := by simpa [hz, hv, pos] using hb
      have mask : Emission w p ⟨pc + 5, x⟩ ⟨pc + 6, a⟩ 1 [] :=
        Emission.op (atCode ⟨5, by simp [numbersCode]⟩)
          (by simp [a, hv, ho, low, Data.put_of_fits (one.of_le (Bool.toNat_le n.bodd))])
      have rep7 : Emission w p ⟨pc + 6, a⟩ ⟨pc + 13, a⟩ 7
          ((List.replicate 7 true).map Command.bit) := by
        simpa [Nat.add_assoc] using emit_rep_true (w := w) a (by simp [a, ho]) 7 (pc + 6)
          (fun i hi => by
            have := atCode ⟨6 + i, show 6 + i < 22 by omega⟩
            simpa [numbersCode, Nat.add_assoc] using by interval_cases i <;> exact this)
      have push := Emission.bit (w := w) a 3 n.bodd (atCode ⟨13, by simp [numbersCode]⟩)
        (by simp [a])
      have half : Emission w p ⟨pc + 14, a⟩ ⟨pc + 15, c⟩ 1 [] :=
        Emission.op (atCode ⟨14, by simp [numbersCode]⟩)
          (by simp [c, a, hv, ho, high, Data.put_of_fits (fit.of_le (Nat.div2_val n ▸
            Nat.div_le_self n 2))])
      have jump := Emission.jump (w := w) c (atCode ⟨15, by simp [numbersCode]⟩)
      obtain ⟨y, tail, hm, hr⟩ := ih n.div2 (Nat.binaryRec_decreasing (Nat.ne_of_gt pos)) c
        (by simp [c]) (by simp [c, a, ho]) (by simp [c, a, hz])
        (fit.of_le (Nat.div2_val n ▸ Nat.div_le_self n 2))
      have frame (i : Fin 9) (h3 : i ≠ 3) (h5 : i ≠ 5) : c.regs i = x.regs i := by
        simp [c, a, Data.set_regs, Function.update_of_ne h3, Function.update_of_ne h5]
      have run := ent.seq (mask.seq (rep7.seq (push.seq (half.seq (jump.seq tail)))))
      refine ⟨y, ?_, hm, fun i h3 h5 => (hr i h3 h5).trans (frame i h3 h5)⟩
      have digits : n.bits = n.bodd :: n.div2.bits := by
        rw [ForMathlib.Nat.bits_of_pos pos, Nat.mod_two_of_bodd, Nat.div2_val]
        cases n.bodd <;> rfl
      rw [digits, show 12 * (n.bodd :: n.div2.bits).length + 2 =
        1 + (1 + (7 + (1 + (1 + (1 + (12 * n.div2.bits.length + 2)))))) by
        simp only [List.length_cons]; omega]
      simpa [digitBits, digits] using run

/-- Exact clock of the word loop. -/
def numbersTicks (xs : List ℕ) : ℕ := (xs.map fun n => 12 * n.bits.length + 10).sum + 2

/-- The stored words are sent in order. -/
theorem numbers_emit {w pc : ℕ} {s : Fin 9} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (numbersCode s pc))
    (hs0 : s ≠ 0) (hs3 : s ≠ 3) (hs5 : s ≠ 5) (xs : List ℕ) (src stride : ℕ) (x : Data 9)
    (pos : 0 < stride) (hs : x.regs 0 = src) (ho : x.regs 1 = 1) (hz : x.regs 4 = 0)
    (hst : x.regs s = stride) (he : x.regs 2 = src + xs.length * stride)
    (fit : Fits w (src + xs.length * stride))
    (hmem : ∀ i : Fin xs.length, x.mem (src + i.val * stride) = xs[i.val])
    (hfit : ∀ i : Fin xs.length, Fits w xs[i.val]) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 22, y⟩ (numbersTicks xs)
        ((numbersBits xs).map Command.bit) ∧
      y.mem = x.mem ∧ ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → i ≠ 5 → y.regs i = x.regs i := by
  have atCode (j : Fin (numbersCode s pc).length) :
      p[pc + j.val]? = (numbersCode s pc)[j.val]? := placed.fetch j j.isLt
  induction xs generalizing x src
  all_goals have hb := Emission.branch (w := w) x (.lt 0 2) (atCode ⟨0, by simp [numbersCode]⟩)
  case nil =>
    have halt := Emission.jump (w := w) x (atCode ⟨1, by simp [numbersCode]⟩)
    have run : Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [] := by simpa [hs, he] using hb
    exact ⟨x, by simpa [numbersTicks, numbersBits] using run.seq halt, rfl,
      fun _ _ _ _ => rfl⟩
  case cons n ns ih =>
    let a := x.set 5 n
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (ns.length * stride), ← Nat.add_assoc]
      at fit he
    rw [ite_eq_left (by
      change x.regs 0 < x.regs 2
      omega)] at hb
    have load : Emission w p ⟨pc + 2, x⟩ ⟨pc + 3, a⟩ 1 [] :=
      Emission.op (atCode ⟨2, by simp [numbersCode]⟩)
        (by simp [Op.eval, a, hs, show x.mem src = n by simpa using hmem ⟨0, by simp⟩])
    obtain ⟨b, digits, bm, br⟩ := digits_emit (w := w) atCode n a (by simp [a])
      (by simp [a, ho]) (by simp [a, hz]) (by simpa using hfit ⟨0, by simp⟩)
    have keep (i : Fin 9) (h3 : i ≠ 3) (h5 : i ≠ 5) : b.regs i = x.regs i := by
      rw [br i h3 h5]
      simp [a, Data.set_regs, Function.update_of_ne h5]
    have b1 : b.regs 1 = true.toNat := (keep 1 (by decide) (by decide)).trans ho
    have rep3 : Emission w p ⟨pc + 16, b⟩ ⟨pc + 19, b⟩ 3
        ((List.replicate 3 true).map Command.bit) := by
      simpa [Nat.add_assoc] using emit_rep_true (w := w) b b1 3 (pc + 16)
        (fun i hi => by
          have := atCode ⟨16 + i, show 16 + i < 22 by omega⟩
          simpa [numbersCode, Nat.add_assoc] using by interval_cases i <;> exact this)
    have c3 := Emission.bit (w := w) b 4 false (atCode ⟨19, by simp [numbersCode]⟩)
      ((keep 4 (by decide) (by decide)).trans hz)
    let c := b.set 0 (src + stride)
    have next : Fits w (src + stride) := fit.of_le (Nat.le_add_right ..)
    have add : Emission w p ⟨pc + 20, b⟩ ⟨pc + 21, c⟩ 1 [] :=
      Emission.op (atCode ⟨20, by simp [numbersCode]⟩)
        (by simp [c, keep 0 (by decide) (by decide), keep s hs3 hs5, hs, hst,
          Data.put_of_fits next])
    have jump := Emission.jump (w := w) c (atCode ⟨21, by simp [numbersCode]⟩)
    have frame (i : Fin 9) (h0 : i ≠ 0) (h3 : i ≠ 3) (h5 : i ≠ 5) : c.regs i = x.regs i := by
      rw [← keep i h3 h5]
      simp [c, Data.set_regs, Function.update_of_ne h0]
    obtain ⟨y, tail, hm, hr⟩ := ih (src + stride) c (by simp [c])
      ((frame 1 (by decide) (by decide) (by decide)).trans ho)
      ((frame 4 (by decide) (by decide) (by decide)).trans hz)
      ((frame s hs0 hs3 hs5).trans hst)
      ((frame 2 (by decide) (by decide) (by decide)).trans he) fit
      (fun i => by
        have at_ := hmem ⟨i.val + 1, by simp⟩
        have cm : c.mem = x.mem := bm
        rw [cm, show src + stride + i.val * stride = src + (i.val + 1) * stride by
          rw [Nat.succ_mul, Nat.add_comm (i.val * stride), Nat.add_assoc]]
        simpa using at_)
      (fun i => by simpa using hfit ⟨i.val + 1, by simp⟩)
    have run := hb.seq (load.seq (digits.seq (rep3.seq (c3.seq (add.seq (jump.seq tail))))))
    refine ⟨y, ?_, hm.trans bm, fun i h0 h3 h5 => (hr i h0 h3 h5).trans (frame i h0 h3 h5)⟩
    rw [show numbersTicks (n :: ns) = 1 + (1 + (12 * n.bits.length + 2 +
      (3 + (1 + (1 + (1 + numbersTicks ns)))))) by
      simp only [numbersTicks, List.map_cons, List.sum_cons]
      omega]
    simpa [numbersBits, numberBits] using run

private theorem digitBits_length (n : ℕ) : (digitBits n).length = 8 * n.bits.length := by
  simp [digitBits, List.length_flatMap, List.sum_replicate]; omega

/-- Each digit costs eight bits and each word ends with a four-bit marker. -/
theorem length_numbersBits (xs : List ℕ) :
    (numbersBits xs).length = (xs.map fun n => 8 * n.bits.length + 4).sum := by
  simp [numbersBits, List.length_flatMap, numberBits, digitBits_length]

/-- Sending an array takes at most three instructions per bit plus two to exit. -/
theorem numbersTicks_le (xs : List ℕ) : numbersTicks xs ≤ 3 * (numbersBits xs).length + 2 := by
  unfold numbersTicks numbersBits
  suffices (xs.map fun n => 12 * n.bits.length + 10).sum ≤ 3 * (xs.flatMap numberBits).length by
    omega
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
      numberBits, digitBits_length, List.length_cons, List.length_nil] at ih ⊢; omega

end Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
