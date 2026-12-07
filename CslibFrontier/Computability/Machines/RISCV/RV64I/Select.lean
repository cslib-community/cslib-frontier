/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.RISCV.RV64I.Register
import CslibFrontier.Foundations.Semantics.LTS.PartialStep

/-!
# An RV64I conditional selector and its architectural trace

A secret bit in `a0` selects the word in `a1` or `a2`. The five linked instructions compute
`right XOR ((left XOR right) AND -bit)` and return through `ra`. The machine fetches and
decodes the actual 20 instruction bytes at address `0x10000`.

`execution` proves the selected result and exact retirement trace for arbitrary secret
bits and words and arbitrary other initial registers. `trace_eq` says every five-step
execution from such a state has that same trace. The observer includes instruction words,
PCs, and next PCs; it excludes the selected result and all register values. These are
original theorems about the explicitly defined RV64I slice, not physical timing results.

Instruction memory and the cleared return target are public. `execution` assumes four-byte
target alignment; `trace_eq` derives it from successful execution. The result ends when JALR
retires; it does not fetch the caller's next instruction.
Clocked RTL and generated Sail refinement remain in #11884 and #11905. The assembly fixture
and its executable-ELF binding check live under `tools/systems/rv64-select/`.

## Main results

* `execution`: a successful execution from arbitrary operands yields the selected word.
* `trace_eq`: every five-step execution has the displayed public retirement trace.
-/

public section

namespace Cslib.RISCV.RV64I.Select

/-- Exact executable text of `select.S` linked at address `0x10000`. -/
@[expose] def bytes : List (BitVec 8) :=
  [0xb3, 0x02, 0xa0, 0x40, 0x33, 0xc3, 0xc5, 0x00, 0x33, 0x73,
    0x53, 0x00, 0x33, 0x45, 0x66, 0x00, 0x67, 0x80, 0x00, 0x00]

/-- Map the executable text at its linked address; other addresses are unmapped. -/
@[expose] def memory : InstructionMemory := fun address =>
  if 0x10000 ≤ address.toNat then bytes[address.toNat - 0x10000]? else none

/-- Entry state with a secret selector bit and words and an arbitrary public return address. -/
@[expose] def start (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64) : State :=
  { pc := 0x10000
    regs := fun r =>
      if r = 1 then returnAddress
      else if r = 10 then if selectLeft then 1 else 0
      else if r = 11 then left
      else if r = 12 then right
      else initial r }

/-- The trace records fetched words and public control transfers, including the JALR target. -/
@[expose] def trace (returnAddress : BitVec 64) : List Retirement :=
  [⟨0x10000, 0x40a002b3, 0x10004⟩,
   ⟨0x10004, 0x00c5c333, 0x10008⟩,
   ⟨0x10008, 0x00537333, 0x1000c⟩,
   ⟨0x1000c, 0x00664533, 0x10010⟩,
   ⟨0x10010, 0x00008067, returnAddress &&& ~~~(1 : BitVec 64)⟩]

private theorem fetch_0 : fetch32 memory 0x10000#64 = some 0x40a002b3#32 := by decide
private theorem fetch_1 : fetch32 memory 0x10004#64 = some 0x00c5c333#32 := by decide
private theorem fetch_2 : fetch32 memory 0x10008#64 = some 0x00537333#32 := by decide
private theorem fetch_3 : fetch32 memory 0x1000c#64 = some 0x00664533#32 := by decide
private theorem fetch_4 : fetch32 memory 0x10010#64 = some 0x00008067#32 := by decide

private theorem decode_0 : decodeRegister 0x40a002b3#32 = some (.register .sub 5 0 10) := rfl
private theorem decode_1 : decodeRegister 0x00c5c333#32 = some (.register .xor 6 11 12) := rfl
private theorem decode_2 : decodeRegister 0x00537333#32 = some (.register .and 6 6 5) := rfl
private theorem decode_3 : decodeRegister 0x00664533#32 = some (.register .xor 10 12 6) := rfl
private theorem decode_4 : decodeRegister 0x00008067#32 = some (.jalr 0 1 0) := rfl

/-- The five fetched instructions select the secret word and return at the cleared target. -/
theorem execution (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64)
    (aligned : (returnAddress &&& ~~~(1 : BitVec 64)).toNat % 4 = 0) :
    ∃ finish, (registerLTS memory).MTr (start selectLeft left right returnAddress initial)
      (trace returnAddress) finish ∧
      finish.read 10 = (if selectLeft then left else right) ∧
      finish.pc = returnAddress &&& ~~~(1 : BitVec 64) := by
  have selectWord : right ^^^ ((left ^^^ right) &&& 0xffffffffffffffff#64) = left := by
    change right ^^^ ((left ^^^ right) &&& BitVec.allOnes 64) = left
    rw [BitVec.and_allOnes, BitVec.xor_comm left right, ← BitVec.xor_assoc]
    simp
  have alignedNat := aligned
  simp only [BitVec.toNat_and] at alignedNat
  change (returnAddress.toNat &&& 0xfffffffffffffffe) % 4 = 0 at alignedNat
  cases selectLeft <;>
    simp [LTS.MTr.cons_iff, LTS.MTr.nil_iff, registerLTS, registerStep, start,
      fetch_0, fetch_1, fetch_2, fetch_3, fetch_4, decode_0, decode_1, decode_2,
      decode_3, decode_4, bind, pure, Option.bind, guard, executeRegister, State.write,
      State.read, alignedNat, trace, Nat.mod_eq_of_lt returnAddress.isLt, selectWord]

/-- Every successful five-step execution has the same public architectural trace, whatever
the secrets. Its successful JALR retirement already entails return-target alignment. -/
theorem trace_eq (selectLeft : Bool) (left right returnAddress : BitVec 64)
    (initial : BitVec 5 → BitVec 64)
    {observations : List Retirement} {finish : State}
    (steps : (registerLTS memory).MTr (start selectLeft left right returnAddress initial)
      observations finish) (length : observations.length = 5) :
    observations = trace returnAddress := by
  have aligned : (returnAddress &&& ~~~(1 : BitVec 64)).toNat % 4 = 0 := by
    obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, [a, b, c, d, e] = observations := by
      simpa [List.length_eq_succ_iff] using length
    by_contra unaligned
    simp only [BitVec.toNat_and] at unaligned
    change (returnAddress.toNat &&& 0xfffffffffffffffe) % 4 ≠ 0 at unaligned
    simp [LTS.MTr.cons_iff, LTS.MTr.nil_iff, registerLTS, registerStep, start,
      fetch_0, fetch_1, fetch_2, fetch_3, fetch_4, decode_0, decode_1, decode_2,
      decode_3, decode_4, bind, pure, Option.bind, guard, executeRegister, State.write,
      State.read, unaligned, Nat.mod_eq_of_lt returnAddress.isLt] at steps
  obtain ⟨expected, expectedSteps, _⟩ :=
    execution selectLeft left right returnAddress initial aligned
  apply (steps.eq_of_length_eq_of_unique_step ?_ expectedSteps length).1
  intro state firstEvent secondEvent firstState secondState firstStep secondStep
  change registerStep memory state = some ⟨firstState, firstEvent⟩ at firstStep
  change registerStep memory state = some ⟨secondState, secondEvent⟩ at secondStep
  have equal := Option.some.inj (firstStep.symm.trans secondStep)
  cases equal
  exact ⟨rfl, rfl⟩

end Cslib.RISCV.RV64I.Select
