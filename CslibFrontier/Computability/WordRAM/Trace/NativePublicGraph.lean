/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer

/-!
# The address plan of the native packed public graph

The native graph program emits physical pair endpoints and then writes the checker pins.
The vertex tags occupy the region between the pair tape and the checker words.

* `NativeLayout`, `nativeLayout`: the addresses of the source tapes and native work regions,
  in their allocation order.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean
open scoped Nat

variable {inputs outputs : ℕ} (c : Circuit signature inputs outputs)

/-- Addresses of the source tapes and native work regions, in their allocation order. -/
structure NativeLayout where
  /-- Padded source rows, starting at the address supplied by the caller. -/
  rows : ℕ
  /-- Literal gate operations, immediately after the source rows. -/
  opcodes : ℕ
  /-- Ordered consumers and the intermediate matching work regions. -/
  consumers : ℕ
  /-- Packed endpoint tape, immediately after the raw endpoint tape. -/
  pairs : ℕ
  /-- Canonical vertex opcodes, immediately after the packed endpoint tape. -/
  tags : ℕ
  /-- Packed checker words, immediately after the vertex opcodes. -/
  pins : ℕ

/-- The fixed address plan for the graph of a standard Boolean circuit. -/
@[expose] def nativeLayout (base : ℕ) : NativeLayout :=
  let opcodes := base + 3 * (c.size + outputs)
  let consumers := opcodes + c.size
  let pairs := packedPairBase c consumers
  let tags := pairs + 8 * (consumerLayout c consumers).count
  let pins := tags + (inputs + c.size + outputs + (orderedConsumers c).length)
  ⟨base, opcodes, consumers, pairs, tags, pins⟩

/-- Packing 24-bit records wastes less than one word at the end, and each occupied
word provides at least one slot per 47 bits. -/
theorem packed_allocation_le (vertices width : ℕ) (h : 24 ≤ width) :
    (vertices ⌈/⌉ (width / 24)) * width ≤ 47 * (vertices + width) := by
  let cap := width / 24
  have hw : width ≤ 47 * cap := by dsimp [cap]; omega
  calc
    (vertices ⌈/⌉ cap) * width ≤ (vertices ⌈/⌉ cap) * (47 * cap) :=
      Nat.mul_le_mul_left _ hw
    _ = 47 * ((vertices ⌈/⌉ cap) * cap) := by ac_rfl
    _ ≤ 47 * (vertices + width) := by
      apply Nat.mul_le_mul_left
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact (Nat.div_mul_le_self _ _).trans (by dsimp [cap]; omega)

/-- The checker word count uses one record per input, gate, output and consumer junction. -/
@[expose] def checkerWordCount (width : ℕ) : ℕ :=
  (inputs + c.size + outputs + (orderedConsumers c).length) ⌈/⌉ (width / 24)

/-- The packed checker region fits a linear bit budget after the canonical tag region. -/
theorem checkerWordCount_volume (width : ℕ) (h : 24 ≤ width) :
    checkerWordCount c width * width ≤ 47 * (inputs + c.size + outputs +
      (2 * c.size + outputs) + width) :=
  (packed_allocation_le _ _ h).trans (by
    have := length_orderedConsumers_le c
    omega)

/-- Bound the pin address without enumerating the consumer junctions. -/
theorem nativeLayout_pins_le (base : ℕ) :
    (nativeLayout c base).pins ≤ (nativeLayout c base).tags + inputs +
      3 * c.size + 2 * outputs := by
  have := length_orderedConsumers_le c
  dsimp only [nativeLayout]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
