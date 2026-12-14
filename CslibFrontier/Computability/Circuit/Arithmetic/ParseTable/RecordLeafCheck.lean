/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Check the leaves against the processor word

The false and true leaf multiplicities at each word position must equal its two
exponents. This test reads the histogram and the wire bits without writing memory.

## Main definitions

* `PairMatches` relates a pair of counters to the input bit.
* `code` and `initial` implement this test across the full word.

## Main results

* `pairs_iff_exponent` identifies the test with equality of exponent vectors.
* `exec` proves the verdict and a linear running time bound.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.LeafCheck

open Cslib.WordRAM

/-- The adjacent counter cells for the false and true inputs match the stored bit. -/
@[expose] def PairMatches (mem : ℕ → ℕ) (word cell : ℕ) : Prop :=
  mem cell = 1 - mem word ∧ mem (cell + 1) = mem word

/-- Comparing the physical counter pairs with the word is equivalent to testing the exponent. -/
theorem pairs_iff_exponent {n : ℕ} (word : Fin n → Bool) (histogram : Fin (n * 2) →₀ ℕ)
    (mem : ℕ → ℕ) (src base : ℕ) (hword : ∀ i : Fin n, mem (src + i.val) = (word i).toNat)
    (htally : ∀ i : Fin (n * 2), mem (base + i.val) = histogram i) :
    (∀ i : Fin n, PairMatches mem (src + i.val) (base + 2 * i.val)) ↔
      histogram = parseExponent word := by
  have hpair (i : Fin n) (b : Bool) :
      mem (base + 2 * i.val + b.toNat) = histogram (wordVariable n (i, b)) := by
    simpa only [wordVariable_val, Nat.add_assoc] using htally (wordVariable n (i, b))
  have hfalse (i : Fin n) :
      mem (base + 2 * i.val) = histogram (wordVariable n (i, false)) := hpair i false
  have htrue (i : Fin n) :
      mem (base + 2 * i.val + 1) = histogram (wordVariable n (i, true)) := hpair i true
  have hcoord (i : Fin n) : PairMatches mem (src + i.val) (base + 2 * i.val) ↔
      (∀ b : Bool, histogram (wordVariable n (i, b)) =
        parseExponent word (wordVariable n (i, b))) := by
    rw [PairMatches, hword, hfalse, htrue]
    cases hi : word i <;> simp [parseExponent_apply, hi, Bool.forall_bool]
  constructor
  · intro h
    apply Finsupp.ext
    intro j
    obtain ⟨⟨i, b⟩, rfl⟩ := (wordVariable n).surjective j
    exact (hcoord i).mp (h i) b
  · rintro rfl i
    exact (hcoord i).mpr fun _ => rfl

private abbrev wordPtr : Fin 10 := 0
private abbrev cellPtr : Fin 10 := 1
private abbrev countReg : Fin 10 := 2
/-- The one-bit output of the signed leaf check. -/
abbrev verdict : Fin 10 := 3
private abbrev one : Fin 10 := 4
private abbrev zero : Fin 10 := 5
private abbrev expectedTrue : Fin 10 := 6
private abbrev expectedFalse : Fin 10 := 7
private abbrev foundFalse : Fin 10 := 8
private abbrev foundTrue : Fin 10 := 9

private def fetch : Code .exact 10 := ram_exact[
  expectedTrue ← *wordPtr; expectedFalse ← one - expectedTrue;
  foundFalse ← *cellPtr; cellPtr ← cellPtr + one;
  foundTrue ← *cellPtr; cellPtr ← cellPtr + one ]

private def advance : Code .exact 10 := ram_exact[
  wordPtr ← wordPtr + one; countReg ← countReg - one ]

private def keep : Code .exact 10 := .op (.copy verdict verdict)
private def reject : Code .exact 10 := .op (.copy verdict zero)

private def check : Code .exact 10 :=
  .branch (.eq foundFalse expectedFalse) (.branch (.eq foundTrue expectedTrue) keep reject) reject

private def body : Code .exact 10 := .seq fetch (.seq check advance)

/-- Fixed loop comparing the adjacent leaf counts at each word position. -/
def code : Code .exact 10 := .loop (.lt zero countReg) body

/-- Register initialization for a word of `size` bits and its paired counter bank. -/
@[expose] def initial (src base size : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![src, base, size, 1, 1, 0, 0, 0, 0, 0], mem⟩

/-- The fixed counter comparison loop has eighteen flat instructions. -/
theorem code_size : code.size = 18 := by
  unfold code
  rfl

private structure State where
  word : ℕ
  bank : ℕ
  count : ℕ
  ok : ℕ
  bitVal : ℕ
  comp : ℕ
  falseCount : ℕ
  trueCount : ℕ
  mem : ℕ → ℕ

private def State.data (q : State) : Data 10 :=
  ⟨![q.word, q.bank, q.count, q.ok, 1, 0, q.bitVal, q.comp, q.falseCount, q.trueCount], q.mem⟩

private def fetched (q : State) : State :=
  { q with
    bank := q.bank + 2
    bitVal := q.mem q.word
    comp := 1 - q.mem q.word
    falseCount := q.mem q.bank
    trueCount := q.mem (q.bank + 1) }

variable {w : ℕ}

private theorem fetch_exec (q : State) (hbit : q.mem q.word ≤ 1) (hf : Fits w (q.bank + 2)) :
    Exec w fetch q.data (fetched q).data 6 := by
  have hs : Fits w (1 - q.mem q.word) := hf.of_le (by omega)
  have h1 : Fits w (q.bank + 1) := hf.of_le (by omega)
  refine WP.Exact.exec ?_
  wram_exec [fetch, State.data, hbit, hs, h1, hf]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

open Classical in
private noncomputable def checked (q : State) : State :=
  { fetched q with ok := if PairMatches q.mem q.word q.bank then q.ok else 0 }

private theorem check_exec (q : State) :
    ExecWithin w check (fetched q).data (checked q).data 4 := by
  by_cases h0 : q.mem q.bank = 1 - q.mem q.word
  · have hc0 : (Cond.eq foundFalse expectedFalse).Holds (fetched q).data := h0
    by_cases h1 : q.mem (q.bank + 1) = q.mem q.word
    · have hc1 : (Cond.eq foundTrue expectedTrue).Holds (fetched q).data := h1
      simp only [checked, PairMatches, h0, h1, and_self, ↓reduceIte, check, keep]
      exact ((Exec.copy_self.within.branch_pos hc1).branch_pos hc0).mono (by omega)
    · have hc1 : ¬(Cond.eq foundTrue expectedTrue).Holds (fetched q).data := h1
      have hstate : (checked q).data = (fetched q).data.set verdict 0 := by
        simp only [checked, PairMatches, h1, and_false, ↓reduceIte]
        apply Data.ext
        · funext i
          fin_cases i <;> rfl
        · rfl
      rw [hstate]
      exact (Exec.copy.within.branch_neg hc1).branch_pos hc0
  · have hc0 : ¬(Cond.eq foundFalse expectedFalse).Holds (fetched q).data := h0
    have hstate : (checked q).data = (fetched q).data.set verdict 0 := by
      simp only [checked, PairMatches, h0, false_and, ↓reduceIte]
      apply Data.ext
      · funext i
        fin_cases i <;> rfl
      · rfl
    rw [hstate]
    exact (Exec.copy.within.branch_neg hc0).mono (by omega)

private def advanced (q : State) : State :=
  { q with word := q.word + 1, count := q.count - 1 }

private theorem advance_exec (q : State) (hp : 0 < q.count)
    (hs : Fits w (q.word + 1)) (hc : Fits w q.count) :
    Exec w advance q.data (advanced q).data 2 := by
  have hsub := hc.of_le (Nat.sub_le q.count 1)
  refine WP.Exact.exec ?_
  wram_exec [advance, State.data, hs, hsub, (by omega : 1 ≤ q.count)]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private theorem loop_exec (k : ℕ) (q : State) (hk : q.count = k)
    (hword : Fits w (q.word + k)) (hbank : Fits w (q.bank + 2 * k))
    (hbits : ∀ i < k, q.mem (q.word + i) ≤ 1) :
    ∃ y, ExecWithin w code q.data y (14 * k + 2) ∧ y.mem = q.mem ∧
      (y.regs verdict = 1 ↔
        q.ok = 1 ∧ ∀ i < k, PairMatches q.mem (q.word + i) (q.bank + 2 * i)) := by
  classical
  induction k generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt zero countReg).Holds q.data := by
      change ¬0 < q.count
      omega
    exact ⟨q.data, .loop_exit hstop, rfl, by change q.ok = 1 ↔ _; simp⟩
  | succ k ih =>
    let q' := advanced (checked q)
    have hgo : (Cond.lt zero countReg).Holds q.data := by
      change 0 < q.count
      omega
    have hword' : Fits w (q.word + 1) := hword.of_le (by omega)
    have hf : Fits w (q.bank + 2) := hbank.of_le (by omega)
    have hc : Fits w q.count := hword.of_le (by omega)
    have hb : q.mem q.word ≤ 1 := by simpa only [Nat.add_zero] using hbits 0 (by omega)
    have ha := advance_exec (checked q) hgo hword' hc
    have hbody := (fetch_exec q hb hf).within.seq ((check_exec q).seq ha.within)
    have hcount : q'.count = k := by
      change q.count - 1 = k
      omega
    have hbits' (i : ℕ) (hi : i < k) : q'.mem (q'.word + i) ≤ 1 := by
      change q.mem (q.word + 1 + i) ≤ 1
      rw [show q.word + 1 + i = q.word + (i + 1) by omega]
      exact hbits (i + 1) (by omega)
    obtain ⟨y, hy, hm, hv⟩ := ih q' hcount
      (hword.of_le (show q.word + 1 + k ≤ q.word + (k + 1) by omega))
      (hbank.of_le (show q.bank + 2 + 2 * k ≤ q.bank + 2 * (k + 1) by omega)) hbits'
    refine ⟨y, (ExecWithin.loop_iter hgo hbody hy).mono (by omega), hm, ?_⟩
    rw [hv]
    have hok : q'.ok = 1 ↔ q.ok = 1 ∧ PairMatches q.mem q.word q.bank := by
      change (if PairMatches q.mem q.word q.bank then q.ok else 0) = 1 ↔ _
      by_cases h : PairMatches q.mem q.word q.bank <;> simp [h]
    rw [hok]
    constructor
    · rintro ⟨⟨hvalid, hhead⟩, htail⟩
      refine ⟨hvalid, fun i hi => ?_⟩
      cases i with
      | zero => exact hhead
      | succ i =>
        have hh := htail i (by omega)
        change PairMatches q.mem (q.word + 1 + i) (q.bank + 2 + 2 * i) at hh
        simpa only [show q.word + 1 + i = q.word + i.succ by omega,
          show q.bank + 2 + 2 * i = q.bank + 2 * i.succ by omega] using hh
    · rintro ⟨hvalid, h⟩
      refine ⟨⟨hvalid, h 0 (by omega)⟩, fun i hi => ?_⟩
      change PairMatches q.mem (q.word + 1 + i) (q.bank + 2 + 2 * i)
      rw [show q.word + 1 + i = q.word + i.succ by omega,
        show q.bank + 2 + 2 * i = q.bank + 2 * i.succ by omega]
      exact h i.succ (by omega)

/-- Comparing all bits takes fourteen ticks per bit plus two and leaves the memory unchanged. -/
theorem exec {n : ℕ} (word : Fin n → Bool) (mem : ℕ → ℕ) (src base : ℕ)
    (hword : Fits w (src + n)) (hbank : Fits w (base + 2 * n))
    (hbits : ∀ i : Fin n, mem (src + i.val) = (word i).toNat) :
    ∃ y, ExecWithin w code (initial src base n mem) y (14 * n + 2) ∧ y.mem = mem ∧
      (y.regs verdict = 1 ↔ ∀ i : Fin n, PairMatches mem (src + i.val) (base + 2 * i.val)) := by
  have hbit (i : ℕ) (hi : i < n) : mem (src + i) ≤ 1 := by
    rw [hbits ⟨i, hi⟩]
    cases word ⟨i, hi⟩ <;> decide
  obtain ⟨y, hy, hm, hv⟩ := loop_exec n ⟨src, base, n, 1, 0, 0, 0, 0, mem⟩
    rfl hword hbank hbit
  refine ⟨y, hy, hm, ?_⟩
  rw [hv]
  exact ⟨fun h i => h.2 i.val i.isLt, fun h => ⟨rfl, fun i hi => h ⟨i, hi⟩⟩⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.LeafCheck

end
