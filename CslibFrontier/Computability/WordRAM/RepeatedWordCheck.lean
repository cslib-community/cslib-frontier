/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Checking repeated copies of a memory block

The scan compares a contiguous range against a periodic source. The last copy
may be partial and the ranges may overlap. In the butterfly verifier the copies
hold carry bits and the source is the terminal row of a bucket.

## Main definitions

* `RepeatedWordCheck.code` reads the two words at each position and clears the
  accumulated verdict if they differ.
* `RepeatedWordCheck.initial` supplies the lengths and base addresses.

## Main results

* `ExecWithin.loop_check_all` accumulates a conjunction over a counted loop
  whose body restores memory after each test.
* `RepeatedWordCheck.exec` identifies the verdict with equality at all visited
  positions and proves that memory is unchanged.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM

/-- A scan starts with an accepting verdict and clears it on a failed test. Each iteration
restores memory, so the verdict checks every visited index against the original memory. -/
theorem ExecWithin.loop_check_all {B : Basis} {r w count ticks : ℕ} {index limit verdict : Fin r}
    {body : Code B r} (fixed : Data r → Prop)
    (test : (ℕ → ℕ) → ℕ → Prop) [∀ m i, Decidable (test m i)]
    (x : Data r) (init : fixed x) (start : x.regs index = 0) (accept : x.regs verdict = 1)
    (size : ∀ s, fixed s → s.regs limit = count)
    (keep : ∀ {s t}, fixed s → ExecWithin w body s t ticks → fixed t)
    (advance : ∀ s, fixed s → s.regs index < count →
      ∃ t, ExecWithin w body s t ticks ∧ t.mem = s.mem ∧ t.regs index = s.regs index + 1 ∧
        t.regs verdict = if test s.mem (s.regs index)
          then s.regs verdict else 0) :
    ∃ y, ExecWithin w (.loop (.lt index limit) body) x y ((ticks + 2) * count + 2) ∧
      y.mem = x.mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ ∀ i < count, test x.mem i) := by
  let P (j : ℕ) (y : Data r) := fixed y ∧ y.mem = x.mem ∧ y.regs verdict ≤ 1 ∧
    (y.regs verdict = 1 ↔ ∀ k < j, test x.mem k)
  obtain ⟨y, run, ⟨_, hm, hb, hv⟩, _⟩ := ExecWithin.loop_count
    (index := index) (limit := limit) (body := body) (x := x) (T := ticks)
    P (fun s h => size s h.1) (by
      rintro s ⟨hs, hmem, bound, checked⟩ hi
      obtain ⟨t, ht, htm, inc, result⟩ := advance s hs hi
      rw [hmem] at result
      refine ⟨t, ht, ⟨keep hs ht, htm.trans hmem, ?_, ?_⟩, inc⟩
      · rw [result]
        split_ifs
        · exact bound
        · exact Nat.zero_le _
      · rw [result, Nat.forall_lt_succ_right]
        split_ifs with bit <;> simp [bit, checked])
    (by simp [start]) ⟨init, rfl, accept.le, by simp [start, accept]⟩
  rw [start, Nat.sub_zero, Nat.mul_comm count] at run
  exact ⟨y, run, hm, hb, hv⟩

namespace RepeatedWordCheck

private abbrev cursor : Fin 10 := 0
private abbrev count : Fin 10 := 1
private abbrev span : Fin 10 := 2
private abbrev firstCopy : Fin 10 := 3
/-- Register holding the comparison source base. -/
abbrev finalRow : Fin 10 := 4
/-- Register holding the unit increment shared with the caller. -/
abbrev one : Fin 10 := 5
/-- The carry comparison verdict. -/
abbrev verdict : Fin 10 := 6
private abbrev launched : Fin 10 := 7
private abbrev terminal : Fin 10 := 8

private def body : Code .exact 10 :=
  .seq (.op (.exactBin .mod terminal cursor span)) <|
  .seq (.op (.exactBin .add terminal finalRow terminal)) <|
  .seq (.op (.exactBin .add launched firstCopy cursor)) <|
  .seq (.op (.load terminal terminal)) <|
  .seq (.op (.load launched launched)) <|
  .seq (.branch (.eq launched terminal) (.op (.copy verdict verdict)) (.op (.const verdict 0)))
    (.op (.exactBin .add cursor cursor one))

/-- Compare a contiguous range against repeated copies of a block of words. -/
def code : Code .exact 10 := .loop (.lt cursor count) body

/-- The caller can use the unit increment after the check. -/
theorem preserves_one : code.Preserves one := by decide

/-- Native runtime arguments, with an accepting empty prefix. -/
@[expose] def initial (length width carry last : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![0, length, width, carry, last, 1, 1, 0, 0, 0], mem⟩

/-- Installing a new comparison source preserves every other argument register. -/
theorem initial_set_finalRow (length width carry before after : ℕ) (mem : ℕ → ℕ) :
    (initial length width carry before mem).set finalRow after =
      initial length width carry after mem :=
  Data.ext (funext fun j => by fin_cases j <;> rfl) rfl

private theorem step_exec {w i width carry last : ℕ} (x : Data 10)
    (hi : x.regs cursor = i) (hw : x.regs span = width)
    (hcarry : x.regs firstCopy = carry) (hl : x.regs finalRow = last) (hone : x.regs one = 1)
    (hpos : 0 < width) (fi : Fits w (i + 1)) (fa : Fits w (carry + i))
    (fb : Fits w (last + i % width)) :
    ∃ y, ExecWithin w body x y 9 ∧ y.mem = x.mem ∧ y.regs cursor = i + 1 ∧
      y.regs verdict =
        if x.mem (carry + i) = x.mem (last + i % width) then x.regs verdict else 0 := by
  have fr := fi.of_le (Nat.mod_le i width |>.trans (Nat.le_succ i))
  wram_exec [body, hi, hw, hcarry, hl, hone, hpos, fi, fa, fb, fr, fits_zero w] <;>
    wram_simp [hc]

/-- The loop makes exactly one comparison for each word and preserves all memory. -/
theorem exec {w length width carry last : ℕ} (mem : ℕ → ℕ)
    (hpos : 0 < length → 0 < width) (hLength : Fits w length)
    (hCarry : ∀ i < length, Fits w (carry + i))
    (hLast : ∀ i < length, Fits w (last + i % width)) :
    ∃ y, ExecWithin w code (initial length width carry last mem) y (11 * length + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ ∀ i < length, mem (carry + i) = mem (last + i % width)) := by
  let fixed (x : Data 10) := x.regs count = length ∧ x.regs span = width ∧
    x.regs firstCopy = carry ∧ x.regs finalRow = last ∧ x.regs one = 1
  refine ExecWithin.loop_check_all (index := cursor) (limit := count) (verdict := verdict)
    (body := body) (count := length) (ticks := 9) fixed
    (fun m i => m (carry + i) = m (last + i % width)) (initial length width carry last mem)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ h => h.1) ?_ ?_
  · rintro z y ⟨zc, zw, zf, zl, zo⟩ he
    exact ⟨(he.regs_eq (by decide)).trans zc, (he.regs_eq (by decide)).trans zw,
      (he.regs_eq (by decide)).trans zf, (he.regs_eq (by decide)).trans zl,
      (he.regs_eq (by decide)).trans zo⟩
  · rintro z ⟨_, zw, zf, zl, zo⟩ hi
    exact step_exec z rfl zw zf zl zo (hpos (Nat.zero_le _ |>.trans_lt hi))
      (hLength.of_le hi) (hCarry _ hi) (hLast _ hi)

end RepeatedWordCheck

end Cslib.WordRAM
