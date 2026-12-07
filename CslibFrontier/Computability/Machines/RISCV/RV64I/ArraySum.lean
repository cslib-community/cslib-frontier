/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Memory
import Mathlib.Tactic.FinCases

/-!
# A callable RV64I array sum

The linked routine loads each doubleword and calls a two-instruction addition helper.
Its 32-byte stack frame saves `ra` and `s0`–`s2`. Words and the accumulator use arithmetic
modulo `2^64`. The code is the 100 bytes of `sum_u64.S`, placed at `0x10000`.

The execution model is the shared single-hart, aligned-access RV64I byte-memory slice.
The Linux probe is a separate conformance check; neither the loader nor Linux is verified
by these statements. The reusable typed compiler and generated Sail correspondence remain
in #11892 and #11884.
-/

public section

namespace Cslib.RISCV.RV64I.ArraySum

/-- The 92-byte `sum_u64` routine followed by its eight-byte `add_words` helper. -/
@[expose] def bytes : List (BitVec 8) :=
  [0x13, 0x01, 0x01, 0xfe, 0x23, 0x3c, 0x11, 0x00, 0x23, 0x38, 0x81, 0x00,
   0x23, 0x34, 0x91, 0x00, 0x23, 0x30, 0x21, 0x01, 0x13, 0x04, 0x05, 0x00,
   0x93, 0x84, 0x05, 0x00, 0x13, 0x09, 0x00, 0x00, 0x63, 0x80, 0x04, 0x02,
   0x83, 0x35, 0x04, 0x00, 0x13, 0x05, 0x09, 0x00, 0xef, 0x00, 0x00, 0x03,
   0x13, 0x09, 0x05, 0x00, 0x13, 0x04, 0x84, 0x00, 0x93, 0x84, 0xf4, 0xff,
   0x6f, 0xf0, 0x5f, 0xfe, 0x13, 0x05, 0x09, 0x00, 0x03, 0x39, 0x01, 0x00,
   0x83, 0x34, 0x81, 0x00, 0x03, 0x34, 0x01, 0x01, 0x83, 0x30, 0x81, 0x01,
   0x13, 0x01, 0x01, 0x02, 0x67, 0x80, 0x00, 0x00, 0x33, 0x05, 0xb5, 0x00,
   0x67, 0x80, 0x00, 0x00]

/-- The exact routine bytes occupy `[0x10000, 0x10064)` in the shared memory map. -/
@[expose] def Loaded (memory : ByteMemory) : Prop :=
  ∀ address, 0x10000 ≤ address.toNat → address.toNat < 0x10064 →
    memory address = bytes[address.toNat - 0x10000]?

private def instructionWords : List (BitVec 32) :=
  [0xfe010113, 0x00113c23, 0x00813823, 0x00913423, 0x01213023, 0x00050413,
   0x00058493, 0x00000913, 0x02048063, 0x00043583, 0x00090513, 0x030000ef,
   0x00050913, 0x00840413, 0xfff48493, 0xfe5ff06f, 0x00090513, 0x00013903,
   0x00813483, 0x01013403, 0x01813083, 0x02010113, 0x00008067, 0x00b50533,
   0x00008067]

private theorem fetch_instruction {memory : ByteMemory} (loaded : Loaded memory)
    (index : Fin 25) :
    fetch32 memory (BitVec.ofNat 64 (0x10000 + 4 * index.val)) =
      some instructionWords[index.val] := by
  change ∀ address, _ → _ → _ at loaded
  fin_cases index <;> simp [fetch32, loaded, instructionWords, bytes, guard, bind, pure]

/-- Loop-head registers: `s0` is the cursor, `s1` the remaining count, and `s2` the sum.
Other registers keep their supplied backing values. -/
@[expose] def loopState (memory : ByteMemory) (cursor remaining sum : BitVec 64)
    (initial : BitVec 5 → BitVec 64) : MemoryState :=
  ⟨⟨0x10020, fun r => if r = 8 then cursor else if r = 9 then remaining
    else if r = 18 then sum else initial r⟩, memory⟩

private def iterationTrace (cursor value : BitVec 64) : List MemoryRetirement :=
  [⟨⟨0x10020, 0x02048063, 0x10024⟩, none⟩,
   ⟨⟨0x10024, 0x00043583, 0x10028⟩, some (.load64 cursor value)⟩,
   ⟨⟨0x10028, 0x00090513, 0x1002c⟩, none⟩,
   ⟨⟨0x1002c, 0x030000ef, 0x1005c⟩, none⟩,
   ⟨⟨0x1005c, 0x00b50533, 0x10060⟩, none⟩,
   ⟨⟨0x10060, 0x00008067, 0x10030⟩, none⟩,
   ⟨⟨0x10030, 0x00050913, 0x10034⟩, none⟩,
   ⟨⟨0x10034, 0x00840413, 0x10038⟩, none⟩,
   ⟨⟨0x10038, 0xfff48493, 0x1003c⟩, none⟩,
   ⟨⟨0x1003c, 0xfe5ff06f, 0x10020⟩, none⟩]

private theorem decode_8 : decodeMemory 0x02048063#32 = some (.register (.beq 9 0 32)) := rfl
private theorem decode_9 : decodeMemory 0x00043583#32 = some (.ld 11 8 0) := rfl
private theorem decode_10 : decodeMemory 0x00090513#32 = some (.register (.addi 10 18 0)) := rfl
private theorem decode_11 : decodeMemory 0x030000ef#32 = some (.register (.jal 1 48)) := rfl
private theorem decode_12 : decodeMemory 0x00050913#32 = some (.register (.addi 18 10 0)) := rfl
private theorem decode_13 : decodeMemory 0x00840413#32 = some (.register (.addi 8 8 8)) := rfl
private theorem decode_14 : decodeMemory 0xfff48493#32 = some (.register (.addi 9 9 0xfff)) := rfl
private theorem decode_15 : decodeMemory 0xfe5ff06f#32 = some (.register (.jal 0 0x1fffe4)) := rfl
private theorem decode_23 :
    decodeMemory 0x00b50533#32 = some (.register (.register .add 10 10 11)) := rfl
private theorem decode_24 : decodeMemory 0x00008067#32 = some (.register (.jalr 0 1 0)) := rfl

private theorem helper_call (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (initial : BitVec 5 → BitVec 64) (loaded : Loaded memory) :
    (memoryLTS writable).MTr ⟨⟨0x1002c, initial⟩, memory⟩
      [⟨⟨0x1002c, 0x030000ef, 0x1005c⟩, none⟩,
       ⟨⟨0x1005c, 0x00b50533, 0x10060⟩, none⟩,
       ⟨⟨0x10060, 0x00008067, 0x10030⟩, none⟩]
      ⟨⟨0x10030, fun r => if r = 10 then initial 10 + initial 11
        else if r = 1 then 0x10030 else initial r⟩, memory⟩ := by
  have f11 : fetch32 memory 0x1002c#64 = some 0x030000ef#32 :=
    fetch_instruction loaded 11
  have f23 : fetch32 memory 0x1005c#64 = some 0x00b50533#32 :=
    fetch_instruction loaded 23
  have f24 : fetch32 memory 0x10060#64 = some 0x00008067#32 :=
    fetch_instruction loaded 24
  iterate 3
    eapply LTS.MTr.stepL
    · simp only [memoryLTS, memoryStep, BitVec.ofNat_eq_ofNat]
      simp only [f11, f23, f24, decode_11, decode_23, decode_24]
      simp only [bind, Except.bind, executeMemory, executeRegister, Option.bind, guard, 
        BitVec.ofNat_eq_ofNat, BitVec.reduceSignExtend, BitVec.reduceAdd, BitVec.toNat_ofNat, 
        Nat.reducePow, Nat.reduceMod, ↓reduceIte, pure, State.write, Bool.and_eq_true, 
        decide_eq_true_eq, bne_iff_ne, ne_eq, Except.pure, Except.ok.injEq, 
        MemoryRetired.mk.injEq, and_true, State.read, BitVec.reduceEq, not_false_eq_true, 
        BitVec.one_eq_zero_iff, reduceCtorEq, and_self, BitVec.add_zero, BitVec.reduceNot, 
        BitVec.reduceAnd, and_not_self]
      rfl
  apply (LTS.MTr.nil_iff _ _ _).mpr
  congr 2
  funext r
  by_cases h10 : r = 10#5 <;> by_cases h1 : r = 1#5 <;> simp [h10, h1]

private theorem advance (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (initial : BitVec 5 → BitVec 64) (loaded : Loaded memory) :
    (memoryLTS writable).MTr ⟨⟨0x10030, initial⟩, memory⟩
      [⟨⟨0x10030, 0x00050913, 0x10034⟩, none⟩,
       ⟨⟨0x10034, 0x00840413, 0x10038⟩, none⟩,
       ⟨⟨0x10038, 0xfff48493, 0x1003c⟩, none⟩,
       ⟨⟨0x1003c, 0xfe5ff06f, 0x10020⟩, none⟩]
      (loopState memory (initial 8 + 8) (initial 9 - 1) (initial 10) initial) := by
  have f12 : fetch32 memory 0x10030#64 = some 0x00050913#32 := fetch_instruction loaded 12
  have f13 : fetch32 memory 0x10034#64 = some 0x00840413#32 := fetch_instruction loaded 13
  have f14 : fetch32 memory 0x10038#64 = some 0xfff48493#32 := fetch_instruction loaded 14
  have f15 : fetch32 memory 0x1003c#64 = some 0xfe5ff06f#32 := fetch_instruction loaded 15
  iterate 4
    eapply LTS.MTr.stepL
    · simp only [memoryLTS, memoryStep, BitVec.ofNat_eq_ofNat]
      simp only [f12, f13, f14, f15, decode_12, decode_13, decode_14, decode_15]
      simp only [executeMemory, executeRegister]
      simp only [bind, Except.bind, pure, Except.pure, State.write, BitVec.ofNat_eq_ofNat, 
        BitVec.reduceAdd, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, State.read, 
        BitVec.reduceEq, ↓reduceIte, BitVec.reduceSignExtend, BitVec.add_zero, Except.ok.injEq, 
        MemoryRetired.mk.injEq, and_true, not_false_eq_true, Option.bind, guard, 
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, and_not_self]
      rfl
  apply (LTS.MTr.nil_iff _ _ _).mpr
  congr 2
  funext r
  by_cases h8 : r = 8#5 <;> by_cases h9 : r = 9#5 <;> by_cases h18 : r = 18#5 <;>
    simp [BitVec.sub_eq_add_neg, h8, h9, h18]

/-- A nonempty loop iteration loads one word and makes the actual helper call. -/
private theorem iteration (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (cursor remaining sum value : BitVec 64) (initial : BitVec 5 → BitVec 64)
    (loaded : Loaded memory) (nonempty : remaining ≠ 0)
    (aligned : cursor.toNat % 8 = 0) (word : read64 memory cursor = some value) :
    ∃ next, (memoryLTS writable).MTr
      (loopState memory cursor remaining sum initial) (iterationTrace cursor value)
      (loopState memory (cursor + 8) (remaining - 1) (sum + value) next) ∧
      (∀ r, r ≠ 1 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 18 → next r = initial r) := by
  have f8 : fetch32 memory 0x10020#64 = some 0x02048063#32 := fetch_instruction loaded 8
  have f9 : fetch32 memory 0x10024#64 = some 0x00043583#32 := fetch_instruction loaded 9
  have f10 : fetch32 memory 0x10028#64 = some 0x00090513#32 := fetch_instruction loaded 10
  change remaining ≠ 0#64 at nonempty
  let args := fun r => if r = 10 then sum else if r = 11 then value
    else (loopState memory cursor remaining sum initial).registers.regs r
  have prepared : (memoryLTS writable).MTr (loopState memory cursor remaining sum initial)
      [⟨⟨0x10020, 0x02048063, 0x10024⟩, none⟩,
       ⟨⟨0x10024, 0x00043583, 0x10028⟩, some (.load64 cursor value)⟩,
       ⟨⟨0x10028, 0x00090513, 0x1002c⟩, none⟩]
      ⟨⟨0x1002c, args⟩, memory⟩ := by
    iterate 3
      eapply LTS.MTr.stepL
      · simp only [memoryLTS, memoryStep, loopState, BitVec.ofNat_eq_ofNat]
        simp only [f8, f9, f10, decode_8, decode_9, decode_10]
        simp only [bind, Except.bind, executeMemory, executeRegister, State.read, 
          BitVec.ofNat_eq_ofNat, BitVec.reduceEq, ↓reduceIte, nonempty, pure, BitVec.reduceAdd, 
          Except.pure, Except.ok.injEq, MemoryRetired.mk.injEq, and_true, 
          BitVec.reduceSignExtend, BitVec.add_zero, aligned, bne_self_eq_false, 
          Bool.false_eq_true, word, State.write, Bool.and_eq_true, decide_eq_true_eq, 
          bne_iff_ne, ne_eq, not_false_eq_true]
        rfl
    apply (LTS.MTr.nil_iff _ _ _).mpr
    congr 2
    funext r
    by_cases h10 : r = 10#5 <;> by_cases h11 : r = 11#5 <;>
      simp [args, loopState, h10, h11]
  let next := fun r => if r = 10 then sum + value else if r = 1 then 0x10030 else args r
  have call : (memoryLTS writable).MTr ⟨⟨0x1002c, args⟩, memory⟩
      [⟨⟨0x1002c, 0x030000ef, 0x1005c⟩, none⟩,
       ⟨⟨0x1005c, 0x00b50533, 0x10060⟩, none⟩,
       ⟨⟨0x10060, 0x00008067, 0x10030⟩, none⟩]
      ⟨⟨0x10030, next⟩, memory⟩ := by
    simpa [next, args] using helper_call memory writable args loaded
  have suffix : (memoryLTS writable).MTr ⟨⟨0x10030, next⟩, memory⟩
      [⟨⟨0x10030, 0x00050913, 0x10034⟩, none⟩,
       ⟨⟨0x10034, 0x00840413, 0x10038⟩, none⟩,
       ⟨⟨0x10038, 0xfff48493, 0x1003c⟩, none⟩,
       ⟨⟨0x1003c, 0xfe5ff06f, 0x10020⟩, none⟩]
      (loopState memory (cursor + 8) (remaining - 1) (sum + value) next) := by
    simpa [next, args, loopState] using advance memory writable next loaded
  refine ⟨next, prepared.comp _ (call.comp _ suffix), ?_⟩
  intro r h1 h8 h9 h10 h11 h18
  simp only [BitVec.ofNat_eq_ofNat] at h1 h8 h9 h10 h11 h18
  simp [next, args, loopState, h1, h8, h9, h10, h11, h18]

/-- Consecutive aligned doublewords in memory, advancing by eight modulo `2^64`.
An empty list does not dereference or require alignment of its address. -/
@[expose] def WordsAt (memory : ByteMemory) (address : BitVec 64) : List (BitVec 64) → Prop
  | [] => True
  | value :: values => address.toNat % 8 = 0 ∧ read64 memory address = some value ∧
      WordsAt memory (address + 8) values

private theorem loop (memory : ByteMemory) (writable : BitVec 64 → Bool)
    (values : List (BitVec 64)) (cursor sum : BitVec 64) (initial : BitVec 5 → BitVec 64)
    (loaded : Loaded memory) (fits : values.length < 2 ^ 64)
    (words : WordsAt memory cursor values) :
    ∃ trace cursor' next, (memoryLTS writable).MTr
      (loopState memory cursor (BitVec.ofNat 64 values.length) sum initial) trace
      (loopState memory cursor' 0 (values.foldl (· + ·) sum) next) ∧
      (∀ r, r ≠ 1 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 18 → next r = initial r) := by
  induction values generalizing cursor sum initial with
  | nil => exact ⟨[], cursor, initial, .refl, fun _ _ _ _ _ _ _ => rfl⟩
  | cons value values ih =>
    obtain ⟨aligned, word, rest⟩ := words
    have nonempty : BitVec.ofNat 64 (value :: values).length ≠ 0 := by
      intro equal
      have equalNat := congrArg BitVec.toNat equal
      change (value :: values).length % 2 ^ 64 = 0 at equalNat
      rw [Nat.mod_eq_of_lt fits] at equalNat
      simp at equalNat
    obtain ⟨middle, first, firstFrame⟩ := iteration memory writable cursor
      (BitVec.ofNat 64 (value :: values).length) sum value initial loaded nonempty aligned word
    simp only [List.length_cons, BitVec.ofNat_add, BitVec.ofNat_eq_ofNat,
      BitVec.add_sub_cancel] at first
    obtain ⟨trace, cursor', next, remaining, remainingFrame⟩ :=
      ih (cursor + 8) (sum + value) middle (by simpa using Nat.lt_of_succ_lt fits) rest
    refine ⟨iterationTrace cursor value ++ trace, cursor', next, ?_, ?_⟩
    · simpa only [List.length_cons, List.foldl_cons, BitVec.ofNat_add,
        BitVec.ofNat_eq_ofNat] using first.comp _ remaining
    intro r h1 h8 h9 h10 h11 h18
    exact (remainingFrame r h1 h8 h9 h10 h11 h18).trans (firstFrame r h1 h8 h9 h10 h11 h18)

end Cslib.RISCV.RV64I.ArraySum
