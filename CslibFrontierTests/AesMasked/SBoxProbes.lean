/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontierTests.AesMasked.SBox

/-!
# The glitch-extended probes of OpenTitan's masked S-box keep the input shares apart

The S-box netlist `CslibFrontierTests.AesMasked.aesSBoxDom` (generated from OpenTitan's
`aes_sbox_dom`) receives the byte to substitute as two shares, `data_i` (signals `5` to `12`) and
`mask_i` (signals `13` to `20`). Its support certificate
(`CslibFrontierTests.AesMasked.aesSBoxDom_supportCheck`) shows that the glitch-extended probe of
no signal contains a bit of both shares: the combinational cone of every gate and every flip-flop
input reaches at most one of the two input shares. So in one clock cycle, with the flip-flops'
values fixed, every signal is a function of one input share and of the flip-flops and other
inputs. The check concerns the primary share inputs only: in the later stages the shares meet
through flip-flops and the DOM multipliers' fresh randomness, which the security proof built on
these supports treats.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AesMasked

open Cslib Cslib.Digital Cslib.Digital.Netlist

/-- The bit mask of the input share `data_i`: signals `5` to `12`. -/
def dataShare : ℕ := 0xFF <<< 5

/-- The bit mask of the input share `mask_i`: signals `13` to `20`. -/
def maskShare : ℕ := 0xFF <<< 13

/-- No glitch-extended probe of the S-box contains a bit of both input shares. -/
theorem aesSBoxDom_support_one_share :
    (List.range aesSBoxDom.signalCount).all (fun j =>
      aesSBoxDom.support aesSBoxDomSupports j &&& dataShare == 0 ||
        aesSBoxDom.support aesSBoxDomSupports j &&& maskShare == 0) = true := by
  decide +kernel

/-- **Every signal of the S-box sees at most one input share** in one clock cycle: it does not
depend on `data_i`, or it does not depend on `mask_i`, whatever the other inputs and the
state. -/
theorem aesSBoxDom_signal_one_share {j : ℕ} (hj : j < aesSBoxDom.signalCount) :
    (∀ (u u' : BitString aesSBoxDom.inputs) (x : BitString aesSBoxDom.regs),
        (∀ i : Fin aesSBoxDom.inputs, dataShare.testBit i = false → u i = u' i) →
          (aesSBoxDom.signals u x).getD j false = (aesSBoxDom.signals u' x).getD j false) ∨
      ∀ (u u' : BitString aesSBoxDom.inputs) (x : BitString aesSBoxDom.regs),
        (∀ i : Fin aesSBoxDom.inputs, maskShare.testBit i = false → u i = u' i) →
          (aesSBoxDom.signals u x).getD j false = (aesSBoxDom.signals u' x).getD j false := by
  have h := List.all_eq_true.1 aesSBoxDom_support_one_share j (List.mem_range.2 hj)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact .inl fun u u' x hu =>
      getD_signals_eq_of_support_and aesSBoxDom_supportCheck h hu fun _ _ => rfl
  · exact .inr fun u u' x hu =>
      getD_signals_eq_of_support_and aesSBoxDom_supportCheck h hu fun _ _ => rfl

end CslibFrontierTests.AesMasked
