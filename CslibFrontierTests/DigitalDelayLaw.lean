/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Digital.DelayLaw
import CslibFrontier.Languages.Digital.NetlistText

/-! # Tests for the cone of influence and the delay law: a synthesized delay block

The client is a random-delay block written in Verilog and synthesized by Yosys to the gates of
`Cslib.Digital.Netlist`:

```verilog
module delay_block(input clk, input [2:0] r, input [1:0] key, output en, output [1:0] q);
  reg [2:0] cnt;
  reg [1:0] acc;
  assign en = (cnt == 3'd0);
  assign q = acc;
  always @(posedge clk) begin
    if (en) cnt <= r; else cnt <= cnt - 3'd1;
    if (en) acc <= {acc[0] ^ key[1], acc[1] ^ key[0] ^ acc[0]};
  end
endmodule
```

A 3-bit down counter `cnt` is loaded from 3 generator bits `r` whenever it is zero; the enable
`en = (cnt == 0)` gates a 2-bit datapath `acc` that mixes in a 2-bit secret `key`. The generator
is not part of the netlist: its bits are the inputs `r0` to `r2`, and their uniformity is the
assumption of the delay law.

The text `delayBlockText` was produced by Yosys 0.62 with
`read_verilog delay_block.v; synth -top delay_block -flatten; dfflegalize -cell $_DFF_P_ x;`
`abc -g AND,OR,XOR,XNOR; opt_clean; write_json delay_block.json`, then converted from the JSON
to this library's netlist text by an untrusted script (not in the repository; the clock port
is dropped, since all flip-flops are on the common clock). Neither tool is trusted: the tests
read the text with the library's reader and check everything about it in the kernel.

* **The reading**: the text is the netlist `delayBlock` (5 inputs, 5 flip-flops, 23 gates); the
  enable `en` is signal `16`, and the key inputs are signals `3` and `4`.
* **Secret independence** (`delayBlock_secretFree`): the cone of `en` contains no key input, so
  `en` has the same value at every cycle for every key (`en_eq_of_key`).
* **The delay law** (`delayLaw_eq_uniform`): for every key, every later input sequence and every
  state whose counter is zero, the delay after a decision is uniform on `{0, ..., 7}` under uniform
  generator bits, and every delay has probability at most `1/8` (`delayLaw_le`).
* **Negative and boundary witnesses**: the cone of the datapath bit `q0` contains the key
  (`not_secretFree_q0`); with `q0` in place of the enable, the selector does not ignore its inputs
  (`not_ignoresInputs_q0`); the seed with delay `7` times out at the bound `7`
  (`delay_seven_bound_seven`), so at that bound the delays are not those of a uniform law
  (`delays_bound_seven`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DigitalDelayLaw

open Cslib Cslib.Digital Cslib.Digital.Text MeasureTheory

/-- The delay block, as converted from the Yosys output. -/
def delayBlockText : String := ".title delay_block, converted from Yosys JSON
.input r0
.input r1
.input r2
.input key0
.input key1
FF0 dff cnt0 n21
FF1 dff cnt1 n25
FF2 dff cnt2 n28
FF3 dff q0 n31
FF4 dff q1 n35
U0 not n12 cnt0
U1 not n14 cnt1
U2 or n16 cnt1 cnt2
U3 and n17 n12 n14
U4 or n18 cnt0 cnt1
U5 or n19 cnt2 n18
U6 not en n19
U7 or n20 r0 n16
U8 and n21 n12 n20
U9 and n22 cnt0 cnt1
U10 or n23 cnt2 r1
U11 and n24 n17 n23
U12 or n25 n22 n24
U13 and n26 cnt2 n18
U14 and n27 r2 en
U15 or n28 n26 n27
U16 xnor n29 key0 q1
U17 or n30 n19 n29
U18 xnor n31 q0 n30
U19 xor n32 q0 key1
U20 and n33 en n32
U21 and n34 q1 n19
U22 or n35 n33 n34
.end
"

/-- The netlist of `delayBlockText`: signals `0` to `4` are `r0` to `r2`, `key0`, `key1`;
signals `5` to `9` are `cnt0` to `cnt2`, `q0`, `q1`; gate `Uj` is signal `10 + j`, so `en` is
signal `16`. -/
def delayBlock : Netlist where
  inputs := 5
  next := [18, 22, 25, 28, 32]
  gates := [(.not, [5]), (.not, [6]), (.or, [6, 7]), (.and, [10, 11]), (.or, [5, 6]),
    (.or, [7, 14]), (.not, [15]), (.or, [0, 12]), (.and, [10, 17]), (.and, [5, 6]),
    (.or, [7, 1]), (.and, [13, 20]), (.or, [19, 21]), (.and, [7, 14]), (.and, [2, 16]),
    (.or, [23, 24]), (.xnor, [3, 9]), (.or, [15, 26]), (.xnor, [8, 27]), (.xor, [8, 4]),
    (.and, [16, 29]), (.and, [9, 15]), (.or, [30, 31])]

/-- **The reading of the text** gives `delayBlock`. -/
theorem delayBlockText_parse :
    (parse delayBlockText).toOption.map ParsedNetlist.netlist = some delayBlock := by
  decide +kernel

/-- The enable `en`. -/
abbrev en : ℕ := 16

/-- **No path leads from the key to the enable**: the cone of `en` is closed and contains no key
input. -/
theorem delayBlock_secretFree : delayBlock.secretFree [3, 4] [en] = true := by
  decide +kernel

/-- The cone of `en` contains the counter's flip-flops (signals `5` to `7`) and not the
datapath's. -/
theorem cone_regs (i : Fin delayBlock.regs) (hi : delayBlock.inputs + i ∈ delayBlock.cone [en]) :
    (i : ℕ) < 3 := by
  have hc : (delayBlock.cone [en]).all (fun j => j != 8 && j != 9) = true := by decide +kernel
  have := List.all_eq_true.1 hc _ hi
  have hlt := i.isLt
  simp only [delayBlock, Netlist.regs, List.length_cons, List.length_nil, bne_iff_ne, ne_eq,
    Bool.and_eq_true] at this hlt
  omega

/-- **The enable does not depend on the key**: two runs whose generator bits agree, from states
whose counters agree, have the same enable at every cycle, whatever the keys and datapaths. -/
theorem en_eq_of_key {us us' : ℕ → BitString delayBlock.inputs}
    {x x' : BitString delayBlock.regs} (hu : ∀ t (i : Fin 5), (i : ℕ) < 3 → us t i = us' t i)
    (hx : ∀ i : Fin 5, (i : ℕ) < 3 → x i = x' i) (t : ℕ) :
    delayBlock.value us x t en = delayBlock.value us' x' t en :=
  delayBlock.value_eq_of_secretFree delayBlock_secretFree
    (fun t i hi => hu t i (by simp at hi; omega)) (fun i hi => hx i (cone_regs i hi)) t en
    (by simp)

/-- The inputs of a decision: the generator bits `s` followed by the key. -/
def decision (s : BitString 3) (key : BitString 2) : BitString delayBlock.inputs :=
  Fin.append s key

/-- The input sequence of a decision with the generator bits `s` at cycle `0` and the inputs
`rest t` at the later cycles. -/
def decisionSeq (key : BitString 2) (rest : ℕ → BitString delayBlock.inputs) (s : BitString 3) :
    ℕ → BitString delayBlock.inputs :=
  fun t => if t = 0 then decision s key else rest t

/-- The zero key. -/
def key0 : BitString 2 := fun _ => false

/-- The zero state. -/
def zero : BitString delayBlock.regs := fun _ => false

/-- **The counter ignores its inputs while counting**, for each of the `8` decisions from the
zero state. -/
theorem ignoresInputs_all :
    (BitString.enum 3).all (fun s => delayBlock.ignoresInputs en 8 (decision s key0) zero) =
      true := by
  decide +kernel

/-- **The delays of the `8` seeds** are `0, ..., 7`, in the order of `Cslib.BitString.enum`. -/
theorem delays :
    (BitString.enum 3).map (fun s => delayBlock.delay (fun _ => decision s key0) zero en 8) =
      (List.range (2 ^ 3)).map some := by
  decide +kernel

/-- The delay of a decision, for any key, later inputs and datapath state, is that of the
decision with the zero key, the inputs held and the zero state. -/
theorem delay_eq (key : BitString 2) (rest : ℕ → BitString delayBlock.inputs)
    (x : BitString delayBlock.regs) (hx : ∀ i : Fin 5, (i : ℕ) < 3 → x i = false)
    (s : BitString 3) :
    delayBlock.delay (decisionSeq key rest s) x en 8 =
      delayBlock.delay (fun _ => decision s key0) zero en 8 := by
  have h1 : delayBlock.delay (decisionSeq key rest s) x en 8 =
      delayBlock.delay (decisionSeq key0 rest s) zero en 8 := by
    have hv : (fun d => delayBlock.value (decisionSeq key rest s) x (d + 1) en) =
        fun d => delayBlock.value (decisionSeq key0 rest s) zero (d + 1) en := by
      funext d
      refine en_eq_of_key (fun t i hi => ?_) hx (d + 1)
      unfold decisionSeq
      split_ifs
      · change Fin.append s key (Fin.castAdd 2 ⟨i, hi⟩) =
          Fin.append s key0 (Fin.castAdd 2 ⟨i, hi⟩)
        rw [Fin.append_left, Fin.append_left]
      · rfl
    rw [Netlist.delay, Netlist.delay, hv]
  have hig : delayBlock.ignoresInputs en 8 (decision s key0) zero = true :=
    List.all_eq_true.1 ignoresInputs_all s (BitString.mem_enum _ _)
  exact h1.trans (Netlist.delay_eq_of_ignoresInputs hig (us := decisionSeq key0 rest s)
    rfl)

/-- **The delay law of the synthesized block is uniform on `{0, ..., 7}`**, under uniform
generator bits, for every key, every later input sequence and every state whose counter is
zero. -/
theorem delayLaw_eq_uniform (key : BitString 2) (rest : ℕ → BitString delayBlock.inputs)
    (x : BitString delayBlock.regs) (hx : ∀ i : Fin 5, (i : ℕ) < 3 → x i = false) :
    delayBlock.delayLaw (decisionSeq key rest) x en 8 =
      Measure.uniformOfFinset ((Finset.range (2 ^ 3)).map Nat.castEmbedding) := by
  have h : delayBlock.delayLaw (decisionSeq key rest) x en 8 =
      delayBlock.delayLaw (fun s _ => decision s key0) zero en 8 := by
    simp only [Netlist.delayLaw, delay_eq key rest x hx]
  rw [h]
  exact Netlist.delayLaw_eq_uniform delays

/-- **The maximum probability is `1/8`**: every delay has probability at most `1/8`. -/
theorem delayLaw_le (key : BitString 2) (rest : ℕ → BitString delayBlock.inputs)
    (x : BitString delayBlock.regs) (hx : ∀ i : Fin 5, (i : ℕ) < 3 → x i = false)
    (d : ℕ∞) :
    delayBlock.delayLaw (decisionSeq key rest) x en 8 {d} ≤ (2 ^ 3 : ENNReal)⁻¹ := by
  have h : delayBlock.delayLaw (decisionSeq key rest) x en 8 =
      delayBlock.delayLaw (fun s _ => decision s key0) zero en 8 := by
    simp only [Netlist.delayLaw, delay_eq key rest x hx]
  rw [h]
  exact Netlist.delayLaw_apply_le delays d

/-! ### Negative and boundary witnesses -/

/-- The datapath bit `q0`. -/
abbrev q0 : ℕ := 8

/-- **The cone of `q0` contains the key**: `q0` mixes in `key0` and `key1` through the
flip-flops `FF3` and `FF4`, so the check rejects it. -/
theorem not_secretFree_q0 : delayBlock.secretFree [3, 4] [q0] = false := by
  decide +kernel

/-- **With `q0` in place of the enable, the selector does not ignore its inputs**: right after
the decision with the zero seed, `q0` is low while the counter, at zero, is reloaded from the
generator bits. -/
theorem not_ignoresInputs_q0 :
    delayBlock.ignoresInputs q0 8 (decision (fun _ => false) key0) zero = false := by
  decide +kernel

/-- The seed `7`: all generator bits high. -/
def seven : BitString 3 := fun _ => true

/-- **The seed `7` has the delay `7`**: the enable is high again at cycle `8`. -/
theorem delay_seven : delayBlock.delay (fun _ => decision seven key0) zero en 8 = some 7 := by
  decide +kernel

/-- The enable is high at cycle `8` after the decision with the seed `7`. -/
theorem en_eight : delayBlock.value (fun _ => decision seven key0) zero 8 en = true :=
  (Netlist.delay_eq_some_iff.1 delay_seven).2.1

/-- **A timeout is not a delay**: at the bound `7`, the seed `7` times out. -/
theorem delay_seven_bound_seven :
    delayBlock.delay (fun _ => decision seven key0) zero en 7 = none := by
  decide +kernel

/-- The enable stays low at the cycles `1` to `7` after the decision with the seed `7`. -/
theorem en_low (i : ℕ) (hi : i < 7) :
    delayBlock.value (fun _ => decision seven key0) zero (i + 1) en = false :=
  Netlist.delay_eq_none_iff.1 delay_seven_bound_seven i hi

/-- **At the bound `7` the delays are not uniform**: the premise of
`Cslib.Digital.Netlist.delayLaw_eq_uniform` fails, since the seed `7` times out. -/
theorem delays_bound_seven :
    (BitString.enum 3).map (fun s => delayBlock.delay (fun _ => decision s key0) zero en 7) ≠
      (List.range (2 ^ 3)).map some := by
  decide +kernel

end CslibFrontierTests.DigitalDelayLaw
