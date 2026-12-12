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

/-- Advance `evalCode` by one gate using a free output variable so `whnf` never duplicates
the 23-gate DAG. -/
private theorem evalCode_step {vals res : List Bool} {op : Op} {args : List ℕ}
    {gs : List (Op × List ℕ)} {out : Bool}
    (hout : interpretation op (fun a => args[a.val]?.elim false (vals.getD · false)) = out)
    (hrest : Cslib.Circuits.evalCode interpretation false (vals ++ [out]) gs = res) :
    Cslib.Circuits.evalCode interpretation false vals ((op, args) :: gs) = res := by
  change Cslib.Circuits.evalCode interpretation false
    (vals ++ [interpretation op (fun a => args[a.val]?.elim false (vals.getD · false))]) gs = res
  rw [hout, hrest]

/-- Linear gate-by-gate evaluation of `delayBlock.signalsList` with free wire variables so
every gate step is O(1) with zero expression blowup. -/
private theorem signalsList_delayBlock_aux
    (r0 r1 r2 k0 k1 c0 c1 c2 q0 q1
     n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20
     n21 n22 n23 n24 n25 n26 n27 n28 n29 n30 n31 n32 : Bool)
    (h10 : (!c0) = n10) (h11 : (!c1) = n11) (h12 : (c1 || c2) = n12)
    (h13 : (n10 && n11) = n13) (h14 : (c0 || c1) = n14) (h15 : (c2 || n14) = n15)
    (h16 : (!n15) = n16) (h17 : (r0 || n12) = n17) (h18 : (n10 && n17) = n18)
    (h19 : (c0 && c1) = n19) (h20 : (c2 || r1) = n20) (h21 : (n13 && n20) = n21)
    (h22 : (n19 || n21) = n22) (h23 : (c2 && n14) = n23) (h24 : (r2 && n16) = n24)
    (h25 : (n23 || n24) = n25) (h26 : (!(k0 ^^ q1)) = n26) (h27 : (n15 || n26) = n27)
    (h28 : (!(q0 ^^ n27)) = n28) (h29 : (q0 ^^ k1) = n29) (h30 : (n16 && n29) = n30)
    (h31 : (q1 && n15) = n31) (h32 : (n30 || n31) = n32) :
    delayBlock.signalsList [r0, r1, r2, k0, k1] [c0, c1, c2, q0, q1] =
      [r0, r1, r2, k0, k1, c0, c1, c2, q0, q1,
       n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
       n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32] := by
  unfold Netlist.signalsList delayBlock
  dsimp only [List.cons_append, List.nil_append]
  repeat
    refine evalCode_step (by assumption) ?_
    dsimp only [List.cons_append, List.nil_append]
  rfl

/-- Symbolic one-cycle evaluation of `delayBlock` on an arbitrary 5-bit input and 5-bit state:
the enable `en` and next-state register tuple reduce directly to closed-form Boolean expressions
without kernel-enumerating all `32` input vectors per cycle. -/
private theorem signalsList_delayBlock (r0 r1 r2 k0 k1 c0 c1 c2 q0 q1 : Bool) :
    (delayBlock.signalsList [r0, r1, r2, k0, k1] [c0, c1, c2, q0, q1]).getD en false =
      !(c2 || (c0 || c1)) ∧
    delayBlock.nextList (delayBlock.signalsList [r0, r1, r2, k0, k1] [c0, c1, c2, q0, q1]) =
      [!c0 && (r0 || (c1 || c2)),
       (c0 && c1) || ((!c0 && !c1) && (c2 || r1)),
       (c2 && (c0 || c1)) || (r2 && !(c2 || (c0 || c1))),
       !(q0 ^^ ((c2 || (c0 || c1)) || !(k0 ^^ q1))),
       (!(c2 || (c0 || c1)) && (q0 ^^ k1)) || (q1 && (c2 || (c0 || c1)))] := by
  have hs := signalsList_delayBlock_aux r0 r1 r2 k0 k1 c0 c1 c2 q0 q1
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hs]
  exact ⟨rfl, rfl⟩

/-- Every `5`-bit word in `BitString.enumList 5` has length `5`, hence is a 5-element list. -/
private theorem mem_enumList_five {u : List Bool} (hu : u ∈ BitString.enumList 5) :
    ∃ u0 u1 u2 u3 u4, u = [u0, u1, u2, u3, u4] := by
  have hlen : u.length = 5 := (BitString.mem_enumList (count := 5) (word := u)).mp hu
  rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨u0, u1, u2, u3, u4, rfl⟩

/-- Along any cycle from any 5-bit state, `delayBlock` either asserts `en` (independent of inputs)
or holds `en = false` with a next state independent of all 5 inputs. -/
private theorem ignoresAux_delayBlock (r0 r1 r2 k0 k1 : Bool) :
    ∀ (n : ℕ) (c0 c1 c2 q0 q1 : Bool),
      delayBlock.ignoresAux en [r0, r1, r2, k0, k1] (BitString.enumList 5) n
        [c0, c1, c2, q0, q1] = true
  | 0, _, _, _, _, _ => rfl
  | n + 1, c0, c1, c2, q0, q1 => by
    simp only [Netlist.ignoresAux, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq]
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases mem_enumList_five hu with ⟨u0, u1, u2, u3, u4, rfl⟩
      rcases signalsList_delayBlock u0 u1 u2 u3 u4 c0 c1 c2 q0 q1 with ⟨heu, hnu⟩
      rcases signalsList_delayBlock r0 r1 r2 k0 k1 c0 c1 c2 q0 q1 with ⟨her, hnr⟩
      rw [heu, her, hnu, hnr]
      cases c0 <;> cases c1 <;> cases c2 <;> simp
    · rcases signalsList_delayBlock r0 r1 r2 k0 k1 c0 c1 c2 q0 q1 with ⟨her, hnr⟩
      rw [her, hnr]
      cases c0 <;> cases c1 <;> cases c2 <;> simp [ignoresAux_delayBlock]

/-- **The counter ignores its inputs while counting**, for each of the `8` decisions from the
zero state. -/
theorem ignoresInputs_all :
    (BitString.enum 3).all (fun s => delayBlock.ignoresInputs en 8 (decision s key0) zero) =
      true := by
  rw [List.all_eq_true]
  intro s _
  unfold Netlist.ignoresInputs
  have hlen_r : (List.ofFn (decision s key0)).length = 5 := List.length_ofFn
  have hlen_y : (List.ofFn (delayBlock.step (decision s key0) zero)).length = 5 := List.length_ofFn
  rcases h1 : List.ofFn (decision s key0) with
      _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨k0, _ | ⟨k1, _ | _⟩⟩⟩⟩⟩ <;> simp [h1] at hlen_r
  rcases h2 : List.ofFn (delayBlock.step (decision s key0) zero) with
      _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨q0, _ | ⟨q1, _ | _⟩⟩⟩⟩⟩ <;> simp [h2] at hlen_y
  exact ignoresAux_delayBlock r0 r1 r2 k0 k1 8 c0 c1 c2 q0 q1

/-- `List.ofFn (decision s key0)` expands directly to the 3 seed bits and 2 zero key bits. -/
private theorem ofFn_decision_key0 (s : BitString 3) :
    List.ofFn (decision s key0) = [s 0, s 1, s 2, false, false] := by
  change List.ofFn (Fin.append s key0 : Fin 5 → Bool) = _
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

/-- One-cycle state transition of `delayBlock` in `List.ofFn` form. -/
private theorem ofFn_step_delayBlock (u : BitString delayBlock.inputs)
    (y : BitString delayBlock.regs) (r0 r1 r2 k0 k1 c0 c1 c2 q0 q1 : Bool)
    (hu : List.ofFn u = [r0, r1, r2, k0, k1]) (hy : List.ofFn y = [c0, c1, c2, q0, q1]) :
    ∃ q0' q1', List.ofFn (delayBlock.step u y) =
      [!c0 && (r0 || (c1 || c2)),
       (c0 && c1) || ((!c0 && !c1) && (c2 || r1)),
       (c2 && (c0 || c1)) || (r2 && !(c2 || (c0 || c1))), q0', q1'] := by
  have hs : List.ofFn (delayBlock.step u y) =
      delayBlock.nextList (delayBlock.signalsList (List.ofFn u) (List.ofFn y)) := by
    apply List.ext_getElem (by simp [Netlist.nextList, delayBlock])
    intro i hi _
    have hi' : i < delayBlock.next.length := by simpa [Netlist.regs] using hi
    simp only [List.getElem_ofFn, Netlist.step, Netlist.signals, Netlist.signalsList,
      Netlist.nextList, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]
  rw [hs, hu, hy, (signalsList_delayBlock r0 r1 r2 k0 k1 c0 c1 c2 q0 q1).2]
  exact ⟨_, _, rfl⟩

/-- The counter bits after `t + 1` cycles (for `t ≤ m`) equal the 3-bit binary representation of
`m - t`, where `m` is the numerical value of the 3-bit seed `s`. -/
private theorem counter_bits_run (s : BitString 3) (t : ℕ)
    (ht : t ≤ (BitString.equivFin 3 s : ℕ)) :
    ∃ q0 q1, List.ofFn (delayBlock.run (fun _ => decision s key0) zero (t + 1)) =
      [decide (((BitString.equivFin 3 s : ℕ) - t) % 2 = 1),
       decide ((((BitString.equivFin 3 s : ℕ) - t) / 2) % 2 = 1),
       decide ((((BitString.equivFin 3 s : ℕ) - t) / 4) % 2 = 1), q0, q1] := by
  induction t with
  | zero =>
    have h0 : List.ofFn zero = [false, false, false, false, false] := by
      change List.ofFn (fun _ : Fin 5 => false) = _
      simp only [List.ofFn_succ, List.ofFn_zero]
    rcases ofFn_step_delayBlock (decision s key0) zero (s 0) (s 1) (s 2) false false
      false false false false false (ofFn_decision_key0 s) h0 with ⟨q0, q1, hq⟩
    refine ⟨q0, q1, ?_⟩
    change List.ofFn (delayBlock.step (decision s key0) zero) = _
    rw [hq]
    have hfin : (BitString.equivFin 3 s : ℕ) =
        (if s 0 then 1 else 0) + 2 * (if s 1 then 1 else 0) + 4 * (if s 2 then 1 else 0) := by
      have hs : s = ![s 0, s 1, s 2] := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      cases s 0 <;> cases s 1 <;> cases s 2 <;> decide
    rw [hfin]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> rfl
  | succ t ih =>
    rcases ih (Nat.le_of_succ_le ht) with ⟨q0, q1, hq⟩
    rcases ofFn_step_delayBlock (decision s key0) _ (s 0) (s 1) (s 2) false false
      _ _ _ q0 q1 (ofFn_decision_key0 s) hq with ⟨q0', q1', hq'⟩
    refine ⟨q0', q1', ?_⟩
    change List.ofFn (delayBlock.step (decision s key0) _) = _
    rw [hq']
    have hlt : (BitString.equivFin 3 s : ℕ) - t < 8 := by
      have := (BitString.equivFin 3 s).isLt
      omega
    have hpos : 0 < (BitString.equivFin 3 s : ℕ) - t := by omega
    have hsub : (BitString.equivFin 3 s : ℕ) - (t + 1) =
        ((BitString.equivFin 3 s : ℕ) - t) - 1 := by omega
    rw [hsub]
    generalize (BitString.equivFin 3 s : ℕ) - t = k at hlt hpos ⊢
    match k, hpos, hlt with
    | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => simp

/-- Every 3-bit seed `s` has exact delay `BitString.equivFin 3 s`. -/
private theorem delay_of_seed (s : BitString 3) :
    delayBlock.delay (fun _ => decision s key0) zero en 8 =
      some (BitString.equivFin 3 s : ℕ) := by
  have hval : ∀ t ≤ (BitString.equivFin 3 s : ℕ),
      delayBlock.value (fun _ => decision s key0) zero (t + 1) en =
        decide ((BitString.equivFin 3 s : ℕ) - t = 0) := by
    intro t ht
    rcases counter_bits_run s t ht with ⟨q0, q1, hq⟩
    change (delayBlock.signalsList (List.ofFn (decision s key0))
      (List.ofFn (delayBlock.run (fun _ => decision s key0) zero (t + 1)))).getD en false = _
    rw [ofFn_decision_key0 s, hq, (signalsList_delayBlock _ _ _ _ _ _ _ _ _ _).1]
    have hlt : (BitString.equivFin 3 s : ℕ) - t < 8 := by
      have := (BitString.equivFin 3 s).isLt
      omega
    generalize (BitString.equivFin 3 s : ℕ) - t = k at hlt ⊢
    match k, hlt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  refine Netlist.delay_eq_some_iff.2 ⟨(BitString.equivFin 3 s).isLt, ?_, ?_⟩
  · simpa using hval _ le_rfl
  · intro i hi
    have h := hval i (Nat.le_of_lt hi)
    have hne : (BitString.equivFin 3 s : ℕ) - i ≠ 0 := by omega
    simpa [hne] using h

/-- **The delays of the `8` seeds** are `0, ..., 7`, in the order of `Cslib.BitString.enum`. -/
theorem delays :
    (BitString.enum 3).map (fun s => delayBlock.delay (fun _ => decision s key0) zero en 8) =
      (List.range (2 ^ 3)).map some := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < 2 ^ 3 := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, BitString.enum_eq_ofFn, List.getElem_ofFn,
    delay_of_seed, Equiv.apply_symm_apply]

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
  have h := congrArg (·[7]?) delays
  have h7 : (BitString.enum 3)[7]? = some seven := by
    rw [BitString.enum_eq_ofFn, List.getElem?_ofFn]
    simp only [show 7 < 2 ^ 3 by decide, ↓reduceDIte, Option.some.injEq]
    funext i
    fin_cases i <;> rfl
  simpa only [List.getElem?_map, h7, Option.map_some, List.getElem?_range (by decide : 7 < 2 ^ 3),
    Option.some.injEq] using h

/-- The enable is high at cycle `8` after the decision with the seed `7`. -/
theorem en_eight : delayBlock.value (fun _ => decision seven key0) zero 8 en = true :=
  (Netlist.delay_eq_some_iff.1 delay_seven).2.1

/-- **A timeout is not a delay**: at the bound `7`, the seed `7` times out. -/
theorem delay_seven_bound_seven :
    delayBlock.delay (fun _ => decision seven key0) zero en 7 = none :=
  Netlist.delay_eq_none_iff.2 (Netlist.delay_eq_some_iff.1 delay_seven).2.2

/-- The enable stays low at the cycles `1` to `7` after the decision with the seed `7`. -/
theorem en_low (i : ℕ) (hi : i < 7) :
    delayBlock.value (fun _ => decision seven key0) zero (i + 1) en = false :=
  Netlist.delay_eq_none_iff.1 delay_seven_bound_seven i hi

/-- **At the bound `7` the delays are not uniform**: the premise of
`Cslib.Digital.Netlist.delayLaw_eq_uniform` fails, since the seed `7` times out. -/
theorem delays_bound_seven :
    (BitString.enum 3).map (fun s => delayBlock.delay (fun _ => decision s key0) zero en 7) ≠
      (List.range (2 ^ 3)).map some := by
  intro h
  have hmem : none ∈ (List.range (2 ^ 3)).map some := by
    rw [← h]
    exact List.mem_map.2 ⟨seven, BitString.mem_enum 3 seven, delay_seven_bound_seven⟩
  rcases List.mem_map.1 hmem with ⟨_, _, hne⟩
  cases hne

end CslibFrontierTests.DigitalDelayLaw
