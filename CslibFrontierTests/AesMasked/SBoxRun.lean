/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.AesMasked.SBox
public import CslibFrontier.Languages.Digital.Lanes
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.SBox
import Mathlib.Data.List.GetD

/-!
# Running OpenTitan's masked S-box netlist in lanes

The S-box netlist `CslibFrontierTests.AesMasked.aesSBoxDom`, run from its reset state (every
flip-flop `0`) with the forward operation, the enable set and the reset released, and the two
input shares `d`, `m` and the randomness `p` held for four cycles, should present the shares of
`sbox (d ⊕ m)` on `data_o` and `mask_o` with `out_req_o` set (the five-cycle protocol of
`aes_sbox_dom.sv`). This module sets up that run for `2048` lanes at a time, the lanes of chunk
`c` being the pairs `(d, m)` with `d < 256` and `8 c ≤ m < 8 c + 8`, and the randomness of each
lane a fixed pseudo-random function of `(d, m)` (`CslibFrontierTests.AesMasked.prdOf`); the
checks are in `CslibFrontierTests.AesMasked.SBoxFunction`.
-/

@[expose] public section

namespace CslibFrontierTests.AesMasked

open Cslib Cslib.Digital Cslib.Digital.Netlist

/-- The signals of the bits of port `s`, the least significant first. -/
def port (s : String) : List ℕ := (aesSBoxDomPorts.lookup s).getD []

/-- The input bits of the run on shares `d`, `m` with randomness `p`, in the order of the netlist's
inputs (`CslibFrontierTests.AesMasked.sboxInput_layout`): `rst_ni = 1` (the reset released),
`en_i = 1`, `out_ack_i = 0`, `op_i = CIPH_FWD = 2'b01` (`aes_pkg.sv`), then `data_i = d`,
`mask_i = m`, `prd_i = p`, each least significant bit first. -/
def sboxInput (d m p : ℕ) : BitString aesSBoxDom.inputs := fun i =>
  if i.val < 5 then (0b01011 : ℕ).testBit i.val
  else if i.val < 13 then d.testBit (i.val - 5)
  else if i.val < 21 then m.testBit (i.val - 13)
  else p.testBit (i.val - 21)

/-- The input layout of `sboxInput` is the netlist's: the ports and their signals. -/
theorem sboxInput_layout :
    port "rst_ni" = [0] ∧ port "en_i" = [1] ∧ port "out_ack_i" = [2] ∧ port "op_i" = [3, 4] ∧
      port "data_i" = List.range' 5 8 ∧ port "mask_i" = List.range' 13 8 ∧
      port "prd_i" = List.range' 21 28 ∧ aesSBoxDom.inputs = 49 := by
  decide +kernel

/-- The 28 bits of randomness of the lane with shares `(d, m)`: a fixed pseudo-random function
(multiplicative hashing); the masked S-box is meant to be correct for every value. -/
def prdOf (d m : ℕ) : ℕ := ((256 * d + m) * 2654435761) % 2 ^ 28

/-- The number of lanes per chunk. -/
abbrev lanes : ℕ := 2048

/-- The shares of lane `ℓ` of chunk `c`. -/
def dOf (ℓ : ℕ) : ℕ := ℓ % 256

/-- The mask share of lane `ℓ` of chunk `c`. -/
def mOf (c ℓ : ℕ) : ℕ := 8 * c + ℓ / 256

/-- The packed inputs of chunk `c`. -/
def chunkInputs (c : ℕ) : ℕ :=
  packWords lanes (List.ofFn fun i => laneWord lanes fun ℓ =>
    sboxInput (dOf ℓ) (mOf c ℓ) (prdOf (dOf ℓ) (mOf c ℓ)) i)

/-- The packed signals of chunk `c` in the fifth cycle, after four steps from the reset state. -/
def chunkSignals (c : ℕ) : ℕ :=
  aesSBoxDom.signalLanes lanes (chunkInputs c)
    ((aesSBoxDom.stepLanes lanes (chunkInputs c))^[4] 0)

/-- The expected output of chunk `c`: bit `k` of `sbox (d ⊕ m)` in each lane, read from the table
of FIPS 197 (`Cslib.Crypto.AES.sbox_eq_sboxTable`). -/
def chunkExpected (c : ℕ) : ℕ :=
  packWords lanes (List.ofFn fun k : Fin 8 => laneWord lanes fun ℓ =>
    (Crypto.AES.sboxTable.getD (dOf ℓ ^^^ mOf c ℓ) 0).testBit k)

/-- **The check of chunk `c`**: in every lane the two output shares add up to the S-box of the
two input shares, and the output is presented (`out_req_o`). -/
def chunkCheck (c : ℕ) : Bool :=
  let V := chunkSignals c
  (packLanes lanes V (port "data_o") ^^^ packLanes lanes V (port "mask_o")) == chunkExpected c &&
    lanesAt lanes V ((port "out_req_o").getD 0 0) == 2 ^ lanes - 1

/-- The lane of chunk `c` with data share `d` and mask share `8 c + j`. -/
private theorem dOf_mOf {c d j : ℕ} (hd : d < 256) :
    dOf (256 * j + d) = d ∧ mOf c (256 * j + d) = 8 * c + j := by
  constructor
  · simp [dOf, Nat.add_mod, hd]
  · simp [mOf, Nat.add_comm (256 * j), Nat.add_mul_div_left _ _ (by norm_num : 0 < 256),
      Nat.div_eq_of_lt hd]

/-- **A checked chunk computes the S-box**: if `chunkCheck c`, then for every data share `d` and
every mask share `8 c + j`, `j < 8`, the netlist run from the reset state for four cycles presents
output shares adding up to `sbox (d ⊕ (8 c + j))`, with `out_req_o` set. -/
theorem sbox_of_chunkCheck {c : ℕ} (hc : chunkCheck c = true) {d j : ℕ} (hd : d < 256)
    (hj : j < 8) (hm : 8 * c + j < 256) :
    let u := sboxInput d (8 * c + j) (prdOf d (8 * c + j))
    let s := aesSBoxDom.signals u ((aesSBoxDom.step u)^[4] fun _ => false)
    (∀ k < 8, (s.getD ((port "data_o").getD k 0) false ^^ s.getD ((port "mask_o").getD k 0) false)
      = (Crypto.AES.sbox (d ^^^ (8 * c + j))).testBit k) ∧
      s.getD ((port "out_req_o").getD 0 0) false = true := by
  intro u s
  have hℓ : 256 * j + d < lanes := by unfold lanes; omega
  obtain ⟨hdℓ, hmℓ⟩ := dOf_mOf (c := c) (j := j) hd
  have hU : laneBits lanes (chunkInputs c) (256 * j + d) = u := by
    rw [chunkInputs, laneBits_packWords hℓ, hdℓ, hmℓ]
  have hX : laneBits (n := aesSBoxDom.regs) lanes
      ((aesSBoxDom.stepLanes lanes (chunkInputs c))^[4] 0) (256 * j + d) =
      (aesSBoxDom.step u)^[4] fun _ => false := by
    rw [laneBits_iterate_stepLanes hℓ, hU]
    congr 1
    funext i
    simp [laneBits]
  have hsig : ∀ x, (chunkSignals c).testBit (lanes * x + (256 * j + d)) = s.getD x false := by
    intro x
    rw [chunkSignals, testBit_signalLanes hℓ, hU, hX]
  simp only [chunkCheck, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hout, hreq⟩ := hc
  refine ⟨fun k hk => ?_, ?_⟩
  · have hd8 : (port "data_o").length = 8 := by decide +kernel
    have hm8 : (port "mask_o").length = 8 := by decide +kernel
    have hexp : (chunkExpected c).testBit (lanes * k + (256 * j + d)) =
        (Crypto.AES.sboxTable.getD (d ^^^ (8 * c + j)) 0).testBit k := by
      rw [chunkExpected, testBit_packWords_ofFn hℓ _ hk, hdℓ, hmℓ]
    have := congrArg (Nat.testBit · (lanes * k + (256 * j + d))) hout
    simp only [Nat.testBit_xor, testBit_packLanes hℓ, hd8, hm8, hk, ↓reduceIte, hsig, hexp] at this
    rw [this, Crypto.AES.sbox_eq_sboxTable (Nat.xor_lt_two_pow (n := 8) (by omega) hm)]
  · have := congrArg (Nat.testBit · (256 * j + d)) hreq
    simp only [testBit_lanesAt hℓ, hsig, Nat.testBit_two_pow_sub_one, hℓ, decide_true] at this
    exact this

end CslibFrontierTests.AesMasked
