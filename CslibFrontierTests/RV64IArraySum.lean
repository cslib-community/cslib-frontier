/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (RV64I callable array-sum precondition witnesses)

import CslibFrontier.Computability.Machines.RISCV.RV64I.ArraySum

/-! # Satisfying calls, including an empty input with a null pointer -/

set_option linter.privateModule false

open Cslib.RISCV.RV64I

private def dataBytes : List (BitVec 8) :=
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]

private def memory : ByteMemory := fun address =>
  if 0x10000 ≤ address.toNat ∧ address.toNat < 0x10064 then
    ArraySum.bytes[address.toNat - 0x10000]?
  else if 0x20000 ≤ address.toNat ∧ address.toNat < 0x20018 then
    dataBytes[address.toNat - 0x20000]?
  else if 0x30000 ≤ address.toNat ∧ address.toNat < 0x30020 then some 0 else none

private def writable (address : BitVec 64) : Bool :=
  0x30000 ≤ address.toNat && address.toNat < 0x30020

private def initial (empty : Bool) : MemoryState :=
  ⟨⟨0x10000, fun r => if r = 1 then 0x40000 else if r = 2 then 0x30020
    else if r = 10 then if empty then 0 else 0x20000
    else if r = 11 then if empty then 0 else 3 else 7⟩, memory⟩

-- This discharges every contract field, including permissions and disjointness.
-- The empty case is admitted even though address zero is unmapped.
example (empty : Bool) : ArraySum.CallPrecondition writable (initial empty)
    (if empty then [] else [0xffffffffffffffff, 3, 7]) := by
  constructor
  · rfl
  · intro address lower upper
    simp [initial, memory, lower, upper]
  · cases empty <;> rfl
  · cases empty <;> simp [initial, State.read, WordsAt, memory, dataBytes, read64]
  · cases empty <;> decide
  · simp [initial, State.read]
  · simp [initial, State.read]
  · intro i hi
    have checked : ∀ i : Fin 32,
        (memory (0x30000#64 + BitVec.ofNat 64 i.val)).isSome = true := by decide
    simpa [initial, State.read] using checked ⟨i, hi⟩
  · intro i hi
    have checked : ∀ i : Fin 32,
        writable (0x30000#64 + BitVec.ofNat 64 i.val) = true := by decide
    simpa [initial, State.read] using checked ⟨i, hi⟩
  · intro position lower upper
    simp only [initial, State.read, BitVec.reduceEq, ↓reduceIte, BitVec.reduceSub]
    simp only [BitVec.toNat_sub, BitVec.reduceToNat, Nat.reducePow, Nat.reduceSub]
    lia
  · cases empty with
    | false =>
      intro i hi
      have checked : ∀ i : Fin 24,
          32 ≤ (0x20000#64 + BitVec.ofNat 64 i.val - 0x30000#64).toNat := by decide
      simpa [initial, State.read] using checked ⟨i, hi⟩
    | true =>
      intro i hi
      exact False.elim (Nat.not_lt_zero i hi)
