/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.AesMasked.SBoxTables
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.DomSBox

/-!
# The DOM register model against the S-box netlist: definitions

The register model of `aes_sbox_dom` (`Cslib.Crypto.AES.DomSBox.registers`), with the outputs of
the registers read from the netlist's register map
(`CslibFrontierTests.AesMasked.aesSBoxDomRegisterMap`) and the input shares and randomness from
its ports; `CslibFrontierTests.AesMasked.groupModelCheck` compares, for one register group and one
cycle of the protocol, the truth table of every flip-flop input with the truth table of the
model's input for that flip-flop. The checks, one declaration per group, are in
`CslibFrontierTests.AesMasked.SBoxModelChecks*`.
-/

@[expose] public section

namespace CslibFrontierTests.AesMasked

open Cslib Cslib.Digital Cslib.Digital.Netlist Cslib.Crypto.AES

/-- The output of a register of the netlist, by RTL instance: its flip-flops' signals. -/
def regOut (r : String) : DomSBox.Vec :=
  ((aesSBoxDomRegisterMap.lookup r).getD []).map BoolExpr.var

/-- The model's registers, on the netlist's signals: `data_i` (signals `5` to `12`), `mask_i`
(`13` to `20`), `prd_i` (`21` to `48`). -/
def sboxRegs : List DomSBox.Reg :=
  DomSBox.registers regOut ((List.range' 5 8).map .var) ((List.range' 13 8).map .var)
    ((List.range' 21 28).map .var)

/-- The model's input of the flip-flop with output signal `s` in cycle `c`. -/
def flopModel (c s : ℕ) : BoolExpr :=
  match aesSBoxDomRegisterMap.find? (·.2.contains s) with
  | some (r, sigs) => DomSBox.regInput sboxRegs c r (sigs.idxOf s) (.var s)
  | none => .var s

/-- **The check of a register group in cycle `c`**: every flip-flop of the register map whose input
is in the group has the same truth table as its model input. -/
def groupModelCheck (c : ℕ) (g : List ℕ × List ℕ × List ℕ) : Bool :=
  (List.range aesSBoxDom.regs).all fun r =>
    let s := aesSBoxDom.inputs + r
    let d := aesSBoxDom.next.getD r 0
    !(g.2.2.contains d && aesSBoxDomRegisterMap.any (·.2.contains s)) ||
      aesSBoxDom.truthTable g.1 (sboxControl c) g.2.1 d ==
        (flopModel c s).evalWord (2 ^ g.1.length) (stableWord g.1.length g.1 (sboxControl c))


/-- **A checked group gives the model**: if the group's cone is closed and its check holds in cycle
`c`, then the input of every flip-flop of the group in the register map has, in every cycle whose
stable signals are given by an assignment `a` of the group's variables and the control valuation
of cycle `c`, the value of its model input. -/
theorem flop_input_eq_model {g : List ℕ × List ℕ × List ℕ} {c : ℕ}
    (hc : aesSBoxDom.coneClosed [] g.2.1 = true) (hcheck : groupModelCheck c g = true)
    {r : ℕ} (hr : r < aesSBoxDom.regs)
    (hd : g.2.2.contains (aesSBoxDom.next.getD r 0) = true)
    (hmap : aesSBoxDomRegisterMap.any (·.2.contains (aesSBoxDom.inputs + r)) = true)
    (hj : aesSBoxDom.next.getD r 0 < aesSBoxDom.inputs + aesSBoxDom.regs ∨
      aesSBoxDom.next.getD r 0 ∈ g.2.1) {a : ℕ} (ha : a < 2 ^ g.1.length) :
    (aesSBoxDom.signals (fun i : Fin aesSBoxDom.inputs => stableAssign g.1 (sboxControl c) a i)
      (fun r : Fin aesSBoxDom.regs =>
        stableAssign g.1 (sboxControl c) a (aesSBoxDom.inputs + r))).getD
        (aesSBoxDom.next.getD r 0) false =
      (flopModel c (aesSBoxDom.inputs + r)).eval (stableAssign g.1 (sboxControl c) a) := by
  have h := List.all_eq_true.1 hcheck r (List.mem_range.2 hr)
  simp only [hd, hmap, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact getD_signals_eq_eval_of_truthTable_eq aesSBoxDom_wellFormed hc hj h ha

end CslibFrontierTests.AesMasked
