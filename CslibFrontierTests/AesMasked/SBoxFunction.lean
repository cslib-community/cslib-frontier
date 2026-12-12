/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.AesMasked.SBoxChunk0
public import CslibFrontierTests.AesMasked.SBoxChunk10
public import CslibFrontierTests.AesMasked.SBoxChunk21
public import CslibFrontierTests.AesMasked.SBoxChunk31

/-!
# OpenTitan's masked S-box netlist computes the AES S-box

The S-box netlist `CslibFrontierTests.AesMasked.aesSBoxDom`, generated from OpenTitan's
`aes_sbox_dom`, is run from its reset state (every flip-flop `0`) with the reset released, the
enable set and the forward operation, its two input shares `d`, `m` and randomness `p` held.
In the fifth cycle (after four steps, the protocol of `aes_sbox_dom.sv`: `out_req_o` is set
when the counter reaches `4`) its output shares `data_o` and `mask_o` add up to
`sbox (d ⊕ m)`, the AES S-box of FIPS 197
(`CslibFrontierTests.AesMasked.aesSBoxDom_computes_sbox`).

**What is checked.** Every data share `d < 256`, with the mask shares `m` of the chunks
`0`, `10`, `21` and `31` (`m = 0` to `7`, `80` to `87`, `168` to `175` and `248` to
`255`: `8192` pairs, `m = 0` the unmasked case), each with its own pseudo-random randomness
`prdOf d m`. The kernel runs `2048` pairs at a time in lanes
(`Cslib.Digital.Netlist.signalLanes`), whose soundness is proved. The other `224` mask shares are
the same check for the other `28` chunks, left out for time: about 25 s and 7.4 GB each.

**The reset state.** One cycle with every input `0` (so `rst_ni = 0`) takes the all-ones state
to the all-zeros state (`CslibFrontierTests.AesMasked.aesSBoxDom_reset`): the synchronous reset
of the netlist clears every flip-flop, as the RTL's reset values `'0` say.
-/

public section

namespace CslibFrontierTests.AesMasked

open Cslib Cslib.Digital Cslib.Digital.Netlist

/-- **The netlist computes the AES S-box** on every data share `d` and every mask share `m` of
the checked chunks, with the randomness `prdOf d m`. -/
theorem aesSBoxDom_computes_sbox {d m : ℕ} (hd : d < 256) (hm : m < 256)
    (hc : m / 8 = 0 ∨ m / 8 = 10 ∨ m / 8 = 21 ∨ m / 8 = 31) :
    let u := sboxInput d m (prdOf d m)
    let s := aesSBoxDom.signals u ((aesSBoxDom.step u)^[4] fun _ => false)
    (∀ k < 8, (s.getD ((port "data_o").getD k 0) false ^^ s.getD ((port "mask_o").getD k 0) false)
      = (Crypto.AES.sbox (d ^^^ m)).testBit k) ∧
      s.getD ((port "out_req_o").getD 0 0) false = true := by
  have hcheck : chunkCheck (m / 8) = true := by
    rcases hc with h | h | h | h <;> rw [h]
    exacts [chunkCheck_0, chunkCheck_10, chunkCheck_21, chunkCheck_31]
  have hsplit : 8 * (m / 8) + m % 8 = m := Nat.div_add_mod m 8
  have := sbox_of_chunkCheck hcheck hd (Nat.mod_lt m (by norm_num)) (by omega)
  rwa [hsplit] at this

/-- **The reset state**: one cycle with every input `0` (`rst_ni = 0`) from the all-ones state
gives the all-zeros state. -/
theorem aesSBoxDom_reset :
    aesSBoxDom.step (fun _ => false) (fun _ => true) = fun _ => false := by
  have h : aesSBoxDom.stepLanes 1 0 (2 ^ aesSBoxDom.regs - 1) = 0 := by decide +kernel
  have hs := laneBits_stepLanes (N := aesSBoxDom) (L := 1) (ℓ := 0) Nat.one_pos 0
    (2 ^ aesSBoxDom.regs - 1)
  rw [h] at hs
  have h0 : ∀ n, laneBits (n := n) 1 0 0 = fun _ => false := fun n => by
    funext i; simp [laneBits]
  have h1 : laneBits (n := aesSBoxDom.regs) 1 (2 ^ aesSBoxDom.regs - 1) 0 = fun _ => true := by
    funext i; simp [laneBits, Nat.testBit_two_pow_sub_one, i.isLt]
  rw [h0, h1] at hs
  exact hs.symm

end CslibFrontierTests.AesMasked
