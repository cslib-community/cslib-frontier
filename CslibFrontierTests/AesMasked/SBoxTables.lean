/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.AesMasked.SBoxCones

/-!
# Truth tables of the S-box's register inputs

Truth tables (`Cslib.Digital.Netlist.truthTable`) of the register inputs of OpenTitan's masked
S-box netlist `CslibFrontierTests.AesMasked.aesSBoxDom`, over the variables of their register
groups (`CslibFrontierTests.AesMasked.aesSBoxDomGroups`), under the control valuation of cycle `c`
of the protocol (`CslibFrontierTests.AesMasked.sboxControl`: the reset released, the enable set,
no acknowledgement, the forward operation, the cycle counter at `c`).

* **The cycle counter.** The counter's register group has no variables; its tables say that in
  every cycle `c < 4` of the protocol the counter's next value is `c + 1`
  (`CslibFrontierTests.AesMasked.aesSBoxDom_counter_step`), the schedule the security proof uses.
* **Cross-checks.** For a group of 9 variables and the largest group (21 variables, `2 ^ 21`
  lanes), the tables in cycles `0` and `2` agree, modulo `1000003`, with an independent
  bit-parallel simulation of the netlist written in Python for this test. Each check takes a few
  seconds in the kernel.
-/

@[expose] public section

namespace CslibFrontierTests.AesMasked

open Cslib.Digital Cslib.Digital.Netlist

/-- The control valuation of cycle `c` of the protocol: `rst_ni = 1`, `en_i = 1`,
`out_ack_i = 0`, `op_i = 2'b01` (signals `0` to `4`) and the counter bits (signals `49` to `51`). -/
def sboxControl (c k : ℕ) : Bool :=
  if k = 0 ∨ k = 1 ∨ k = 3 then true
  else if k = 49 then c % 2 = 1 else if k = 50 then c / 2 % 2 = 1
  else if k = 51 then c / 4 % 2 = 1 else false

/-- The tables of a group's register inputs in cycle `c`. -/
def groupTables (c : ℕ) (g : List ℕ × List ℕ × List ℕ) : List ℕ :=
  g.2.2.map (aesSBoxDom.truthTable g.1 (sboxControl c) g.2.1)

/-- The counter's tables: in cycle `c < 4`, its inputs are the bits of `c + 1`. -/
theorem aesSBoxDomGroup0_tables :
    ∀ c < 4,
      groupTables c aesSBoxDomGroup0 = [(c + 1) % 2, (c + 1) / 2 % 2, (c + 1) / 4 % 2] := by
  decide +kernel

/-- **The counter steps**: in cycle `c < 4` of the protocol, whatever the data, the masks and the
randomness, the inputs of the counter's flip-flops are the bits of `c + 1`. -/
theorem aesSBoxDom_counter_step {c : ℕ} (hc : c < 4) {i : ℕ} (hi : i < 3) :
    (aesSBoxDom.signals (fun k : Fin aesSBoxDom.inputs => sboxControl c k)
      (fun r : Fin aesSBoxDom.regs => sboxControl c (aesSBoxDom.inputs + r))).getD
        (aesSBoxDomGroup0.2.2.getD i 0) false = ((c + 1) / 2 ^ i % 2 == 1) := by
  have h := testBit_truthTable aesSBoxDom_wellFormed aesSBoxDomGroup0.1 (sboxControl c)
    aesSBoxDomGroup0_closed (j := aesSBoxDomGroup0.2.2.getD i 0) (a := 0)
    (by right; interval_cases i <;> decide +kernel) (by decide)
  have e1 : (fun k : Fin aesSBoxDom.inputs => sboxControl c k) =
      fun k : Fin aesSBoxDom.inputs =>
        stableAssign aesSBoxDomGroup0.1 (sboxControl c) 0 k := rfl
  have e2 : (fun r : Fin aesSBoxDom.regs => sboxControl c (aesSBoxDom.inputs + r)) =
      fun r : Fin aesSBoxDom.regs =>
        stableAssign aesSBoxDomGroup0.1 (sboxControl c) 0 (aesSBoxDom.inputs + r) := rfl
  rw [e1, e2, ← h]
  interval_cases c <;> interval_cases i <;> decide +kernel

/-- Cross-check, a group of 9 variables, cycle `0`. -/
theorem aesSBoxDomGroup136_check0 :
    (groupTables 0 aesSBoxDomGroup136).map (· % 1000003) = [486454] := by decide +kernel

/-- Cross-check, a group of 9 variables, cycle `2`. -/
theorem aesSBoxDomGroup136_check2 :
    (groupTables 2 aesSBoxDomGroup136).map (· % 1000003) = [678938] := by decide +kernel

/-- Cross-check, the largest group (21 variables), cycle `0`. -/
theorem aesSBoxDomGroup62_check0 :
    (groupTables 0 aesSBoxDomGroup62).map (· % 1000003) = [107226] := by decide +kernel

/-- Cross-check, the largest group (21 variables), cycle `2`. -/
theorem aesSBoxDomGroup62_check2 :
    (groupTables 2 aesSBoxDomGroup62).map (· % 1000003) = [107226] := by decide +kernel

end CslibFrontierTests.AesMasked
