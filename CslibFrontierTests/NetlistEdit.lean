/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
import all CslibFrontierTests.NetlistText
import CslibFrontier.Languages.Electrical.NetlistEdit

/-! # Tests for edits of netlist text

Each edit of `Cslib.Electrical.Text.Edit` on the RC filter read from its text
(`CslibFrontierTests.NetlistText.rcParsed`): the edited text is shown, read by `parse`, and its
lines are the edited lines (`Edit.toCards_of_parse_text`).

* Opening `C1` leaves a resistive divider; shorting `R1` merges `/out` into `/in`.
* Changing the value of `R1` to `2 kΩ`: a certificate is accepted against the edited text, so
  the edited circuit has the guarantee of `checkText`. Changing it to `-1` gives a netlist that is
  not well formed, and `checkText` rejects it with every certificate.
* Replacing `C1` by an inductor, and bypassing the stage `R1`, `C1` by a wire from `/in` to
  `/out`.
* Merging with the ground renames the other node to `0`; an edit of a missing name is detected by
  `Edit.Names`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.NetlistEdit

open Cslib.Electrical Cslib.Electrical.Text CslibFrontierTests.NetlistText

/-! ### Opening and shorting -/

example : (Edit.open "C1".toList).text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
R1 /in /out 1000
.probe v /out 0
.end
" := by decide +kernel

/-- The netlist read from the RC filter with `C1` open. -/
abbrev rcOpen : ParsedNetlist where
  netlist := { nodes := 2, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1000⟩] }
  probes := [.voltage 2 0]
  nodeNames := ["/in".toList, "/out".toList]
  branchNames := ["V1".toList, "R1".toList]

theorem rcOpen_parse : parse ((Edit.open "C1".toList).text rcParsed) = .ok rcOpen :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The lines of the netlist read from the edited text are the edited lines. -/
example : toCards rcOpen = (Edit.open "C1".toList).apply (toCards rcParsed) :=
  (Edit.toCards_of_parse_text (by decide +kernel) rcOpen_parse).1

example : (Edit.short "R1".toList).text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
C1 /in 0 1e-6
.probe v /in 0
.end
" := by decide +kernel

/-- Shorting a branch to the ground renames its other terminal to `0`. -/
example : (Edit.short "C1".toList).text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
R1 /in 0 1000
.probe v 0 0
.end
" := by decide +kernel

/-! ### Changing a value -/

/-- `R1 = 2 kΩ`. -/
def rc2k : Edit := .setValue "R1".toList 2000

example : rc2k.text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
R1 /in /out 2000
C1 /out 0 1e-6
.probe v /out 0
.end
" := by decide +kernel

/-- The certificate of the RC filter with `R1 = 2 kΩ` (from an untrusted generator). -/
def rc2kCert : NetlistCert where
  dec := {
    k := 1
    r := 4
    T := [[(4, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(2, 1)]]
    Tᵢ := [[(1, 1)], [(2, 1)], [(4, 1)], [(3, 1)], [(0, 1)]]
    U := [[(4, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(2, 1)]]
    Uᵢ := [[(1, 1)], [(2, 1)], [(4, 1)], [(3, 1)], [(0, 1)]]
    LE := [[(0, 1)]]
    UE := [[(0, (1/1000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]
    UF := [[(0, (-1)), (2, (-1))], [(1, (-1)), (2, 1)], [(2, (-2000)), (3, 1)], [(3, (-1))]]
    K := [[(0, (-1/2000 : ℚ))], [(0, (1/2000 : ℚ))], [(0, (1/2000 : ℚ))], []]
    A := [[-500]] }
  real := { W := [[(0, (1/2000 : ℚ))], [(0, (-1/2000 : ℚ))], [(0, (-1/2000 : ℚ))], [(0, (-1))]]
            B := [[(0, 500)]] }
  z₀ := [0, 0, 0, 0, 0]
  P := [[(8589935/8589934592 : ℚ)]]
  lyap := ⟨⟨[[1]], [(8589935/8589934592 : ℚ)]⟩,
    ⟨[[1]], [(1073741875/1073741824 : ℚ)]⟩⟩

/-- The certificate is accepted against the edited text. -/
theorem rc2k_check : checkText (rc2k.text rcParsed) rc2kCert = true := by decide +kernel

/-- The edited circuit has the guarantee of `checkText`. -/
example : ∃ P, parse (rc2k.text rcParsed) = .ok P ∧ rc2kCert.Guarantee P :=
  exists_parse_of_checkText rc2k_check

/-- The original certificate is rejected against the edited text (the time constant changed). -/
example : checkText (rc2k.text rcParsed) rcCert = false := by decide +kernel

/-- `R1 = -1 Ω`: the text is read, but the netlist is not well formed. -/
abbrev rcNeg : ParsedNetlist where
  netlist := { nodes := 2, inputs := 1
               branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (-1)⟩,
                 ⟨2, 0, .capacitor (1 / 1000000)⟩] }
  probes := [.voltage 2 0]
  nodeNames := ["/in".toList, "/out".toList]
  branchNames := ["V1".toList, "R1".toList, "C1".toList]

theorem rcNeg_parse : parse ((Edit.setValue "R1".toList (-1)).text rcParsed) = .ok rcNeg :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **`checkText` rejects the edited text with every certificate.** -/
example (cert : NetlistCert) :
    checkText ((Edit.setValue "R1".toList (-1)).text rcParsed) cert = false :=
  checkText_eq_false_of_check rcNeg_parse (by decide +kernel) cert

/-! ### Replacing an element line and bypassing a stage -/

example : (Edit.replace "C1".toList (.element "L1".toList ["/out".toList, ['0']] (1 / 1000)
    false)).text rcParsed = ".title netlist
V1 /in 0 dc 0 ac
R1 /in /out 1000
L1 /out 0 1e-3
.probe v /out 0
.end
" := by decide +kernel

/-- Bypassing the stage `R1`, `C1` wires `/out` to `/in`. -/
example : (Edit.bypass ["R1".toList, "C1".toList] "/in".toList "/out".toList).text rcParsed =
    ".title netlist
V1 /in 0 dc 0 ac
.probe v /in 0
.end
" := by decide +kernel

/-! ### Names -/

example : (Edit.open "C1".toList).Names (toCards rcParsed) = true := by decide +kernel
example : (Edit.open "C9".toList).Names (toCards rcParsed) = false := by decide +kernel

end CslibFrontierTests.NetlistEdit
