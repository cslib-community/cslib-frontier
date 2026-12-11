/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistText

/-!
# IBIS text: a documented subset of the I/O Buffer Information Specification

A reader (`Cslib.Electrical.Ibis.parse`) for `.ibs` files of the I/O Buffer Information
Specification (IBIS), version 8.0 [IBIS2025], restricted to the keywords that describe the
static and switching behaviour of a buffer: its current-voltage tables, die capacitance, package
parasitics and ramp and waveform data. Section and page numbers below refer to that version
(<https://ibis.org/ver8.0/ver8_0.pdf>). The rules used here are the same in version 7.2
(<https://ibis.org/ver7.2/ver7_2.pdf>), except for the range of `[IBIS Ver]` and the limit on the
first column of `[Pin]` (5 characters in 7.2, 20 in 8.0; not checked here), and except that the
keyword hierarchy is §3.3 in 7.2 and §3.4 in 8.0. The reader is
a plain function, so that a reading `parse s = .ok r` of a given text is proved by the kernel
(`decide_parse`, `CslibFrontier.Tactic.DecideParse`). Every value is read as an exact rational.

## Lines, comments and keywords

* The text is ASCII: every character is a printable ASCII character (`0x20`-`0x7E`), a tab, a
  carriage return or a line feed (§3.2 item 14, pp. 19-20). Lines end with a line feed or a
  carriage return and line feed (§3.2 item 4, p. 19); by item 4 a carriage return belongs only
  before a line feed, but this reader, by its own choice, also treats a lone carriage return as
  a blank. The limit of 1024 characters per line is not checked.
* Everything from the comment character to the end of a line is a comment (§3.2 item 5). The
  comment character is `|` until a line `[Comment Char] c_char` sets it to `c` (§4); `c` must be
  one of the characters §4 allows, and `c_char` may only be followed by blanks or a comment,
  started by `c` or by the comment character in effect, with or without a blank before it
  (item 5: "Anything following the comment character is ignored"). A `[Comment Char]` line
  before the first keyword is rejected (§4: "anywhere in the file after the [IBIS Ver]
  keyword"), and so is one after `[End]`, like any keyword there.
* A **keyword line** starts with `[` in its first column (§3.2 item 6); the keyword ends at the
  first `]` and the words after it are its arguments. Keywords are compared up to case, with `_`
  and a space equivalent (§3.2 items 1 and 7). Every other line is a **row** of the preceding
  keyword: its words are separated by spaces and tabs (§3.2 item 15); blank and comment lines are
  skipped. Subparameter names, model types and names are compared exactly (§3.2 item 1); the
  reserved word `NA` (§3.2 item 2) in any case. A subparameter may be followed by a word `=`
  (as in `R_fixture = 50`, §6.1), which is skipped.
* The first keyword is `[IBIS Ver]`, with one of the versions `1.1, 2.0, 2.1, 3.0, 3.1, 3.2, 4.0,
  4.1, 4.2, 5.0, 5.1, 6.0, 6.1, 7.0, 7.1, 7.2, 8.0`: §4 (p. 32) allows "1.1... 8.0", and the
  versions in that range are those of §2 (pp. 11-16). The last keyword is `[End]` (§4, p. 34).
  By this reader's own choice, not the specification's, only blank and comment lines may follow
  it.

## Values

A value (§3.2 item 8) is a number, `[sign] digits [. digits] [e [sign] digits]` as in
`Cslib.Electrical.Text.value?` (the exponent letter in either case), then optionally letters. If
the first letter is a scaling factor it scales the number: `T` (`1e12`), `G` (`1e9`), `M` (`1e6`),
`k` (`1e3`), `m` (`1e-3`), `u` (`1e-6`), `n` (`1e-9`), `p` (`1e-12`) and `f` (`1e-15`), in this case
only. The remaining letters are a unit and are ignored, as §3.2 item 8 says ("The parser looks at
only one alphabetic character after a numerical entry"); so are all letters when the first is
not a scaling factor (`5.0V`, `0.0s`, `300ohms`). Two readings that this rule permits but that a
reader used to SPICE could take otherwise are rejected rather than guessed: a first letter that
differs from a scaling factor only in case (`t g K U N P F`, so `1F` and `1K` are rejected), and
letters beginning with `meg` in any case (by §3.2 item 8, `1meg` would be `1e-3`). Thus `1.5pF`
is `1.5e-12`, `-100.0mA` is `-0.1`, `1.2345e-12` is itself, and `1.`, `.5`, `1e` and `1F` are
rejected. In tables, `NA` marks data that are not available.

## The keywords read

| keyword | read as |
|---|---|
| `[Component] name` (§5) | a `Component`; its name is its words, joined by single spaces |
| `[Package]` (§5) | rows `R_pkg`, `L_pkg`, `C_pkg`, each `typ min max`, each exactly once |
| `[Pin] signal_name model_name [R_pin L_pin C_pin]` (§5) | rows of three or six columns |
| `[Model] name` (§6.1) | a `Model`; rows `Model_type` and `C_comp` (`typ min max`), each once |
| `[Voltage Range] typ min max` (§6.1) | `Model.voltageRange` |
| `[Pulldown]`, `[Pullup]`, `[GND Clamp]`, `[POWER Clamp]` (§6.1) | rows `V I(typ) I(min) I(max)` |
| `[Ramp]` (§6.1) | rows `dV/dt_r`, `dV/dt_f` (`typ min max`, each `dv/dt`) and `R_load` |
| `[Rising Waveform]`, `[Falling Waveform]` (§6.1) | fixture rows, then `t V(typ) V(min) V(max)` |

In `[Package]`, `C_comp`, `[Voltage Range]` and `[Ramp]` the typical value is required and `NA`
is allowed for the minimum and maximum (§5, §6.1); in the tables, `NA` is allowed in every
column but the first. The ramp rates are kept as written, as the fraction `dv/dt` that §6.1
requires to be "an explicit fraction" that "must not be reduced". The fixture rows of a waveform
are `R_fixture`, `V_fixture`, `V_fixture_min`, `V_fixture_max`, `C_fixture`, `L_fixture`, `R_dut`,
`L_dut` and `C_dut`, each at most once, with `R_fixture` and `V_fixture` required (§6.1); they are
kept in the order written. A pin row has three columns, or six when the `[Pin]` line names the
columns `R_pin`, `L_pin` and `C_pin` (in any order) after `signal_name model_name` (§5).

`[Voltage Range]` is not in the list of #10799 milestone 1, but it is read: by §6.1 (p. 80) it
gives the rail to which the `[Pullup]` and `[POWER Clamp]` tables are referenced, so these tables
mean nothing without it. (The convention "Vtable = Vcc - Voutput" for those tables is stated
under `[Pulldown]`, `[Pullup]`, `[GND Clamp]`, `[POWER Clamp]`, §6.1, p. 91.)

**Model types.** `Model_type` is one of the single-ended types of §6.1 that the keywords above
describe: `Input`, `Output`, `I/O`, `3-state`, `Open_drain`, `I/O_open_drain`, `Open_sink`,
`I/O_open_sink`, `Open_source`, `I/O_open_source`, `Input_ECL`, `Output_ECL`, `I/O_ECL`,
`3-state_ECL` and `Terminator`. The types `Series` and `Series_switch` (described by series
keywords) and the `_diff` types (described by `[External Model]`, Table 1) are rejected.

## Ignored with a note, and rejected

A reading (`Reading`) is the file together with a list of notes, one for each keyword or
subparameter that was ignored. Ignored are:

* the text keywords `[File Name]`, `[File Rev]`, `[Date]`, `[Source]`, `[Notes]`, `[Disclaimer]`,
  `[Copyright]` (§4) and `[Manufacturer]` (§5), with their text, anywhere. By §4 (p. 33) the
  `[Copyright]` text "must be included, verbatim, in any derivative models"; the reading does not
  keep it, and the printer of `CslibFrontier.Languages.Electrical.IbisPrint` does not write it;
* in a `[Model]`: `[Temperature Range]` (the conditions under which the data were taken),
  `[Model Spec]` and `[Receiver Thresholds]` (input thresholds and test conditions, not the
  buffer's current-voltage behaviour), `[ISSO PU]` and `[ISSO PD]` (by §6.1, without them "the
  effect of power supply variations on the I-V tables is not explicitly defined by the model",
  which is the reading here) and `[Composite Current]` (supply current; #10799 milestone 5), with
  their rows;
* the `[Model]` rows `Polarity`, `Enable`, `Vinl`, `Vinh`, `Vmeas`, `Cref`, `Rref`, `Vref`,
  `Rref_diff` and `Cref_diff` (logic sense, thresholds and timing test loads) and the
  `[Component]` rows `Si_location` and `Timing_location`.

Everything else is rejected with a message, so that no data that could change a buffer's
electrical behaviour is silently dropped. In particular `[Algorithmic Model]` (IBIS-AMI) is
rejected: its models are "a compiled library of functions" (§10.1.2). Also rejected: the
`C_comp_pullup`, `C_comp_pulldown`, `C_comp_power_clamp` and `C_comp_gnd_clamp` rows (a choice
between them and `C_comp` is left to the tool, §6.1), the reference keywords (`[Pullup
Reference]`, ...), `[C Comp Corner]`, `[Model Selector]`, `[Submodel]`, `[Driver Schedule]`,
package models, the series, terminator and external-model keywords, a keyword out of place (a
`[Pin]` outside a `[Component]`, a table outside a `[Model]`), a table keyword repeated within a
`[Model]` and a missing `[Package]`, `[Pin]`, `Model_type` or `C_comp`. Not checked are the
specification's limits on lengths and numbers of rows, that a pin's model is defined, the
monotonicity of the tables, the numeric typical values at the first and last points of a
current-voltage table (§6.1, p. 91), and, in waveform tables, increasing times, numeric first and
last entries, and the limits of 1000 rows and 100 tables per model (§6.1, p. 107).

**What a reading of a model guarantees.** This stage reads the syntax of the keywords above; it
does not check which of them a model needs. Two requirements of §6.1 are therefore not checked
here: `[Voltage Range]` is required when the four reference keywords are absent (pp. 80-81),
and since this reader rejects those keywords, every valid model it reads has a voltage range;
and `[Ramp]` is required for every model type but inputs, terminators and the series types
(p. 106). A reading may lack them (an `Output` model with only a `[Pullup]` table is read, with
no note). Checking them, together with the other per-type requirements, belongs to the
validation of #10799 milestone 2, which turns a reading into a model of the electrical behaviour
at a buffer's pin (an IBIS model describes that behaviour only, never the internal logic).

## Implementation notes

The reader is organized as a sequence of pure stages over `List Char`, returning `Except String`
so that kernel reduction via `decide_parse` (defined in `CslibFrontier.Tactic.DecideParse`) can
certify readings of concrete `.ibs` texts directly:

1. **Line lexing (`lex`)**: strips comments using the active comment character (initially `|`),
   handles `[Comment Char]` directives inline so subsequent lines use the updated delimiter, and
   splits remaining lines into keyword lines (`Item.kw`) and word rows (`Item.row`).
2. **Block and section grouping (`group`, `untilEnd`, `sectionize`)**: attaches rows to their
   preceding keyword (`Block`), checks that `[End]` terminates the file with no trailing text, and
   groups blocks under `[Component]` and `[Model]` headers.
3. **Typed section readers (`readComponent`, `readModel`, `readBlocks`)**: validate allowed
   sub-keywords and subparameter rows, record notes for explicitly ignored items, and parse corner,
   table, ramp, waveform, package, and pin records.

Keyword names are compared via `normKw` (case-insensitive, with `_` equivalent to space), whereas
subparameter names, model types, and user identifiers are compared exactly.

## Main definitions

* `Cslib.Electrical.Ibis.IbisFile`, `Cslib.Electrical.Ibis.Component`,
  `Cslib.Electrical.Ibis.Model`: the data read.
* `Cslib.Electrical.Ibis.value?`: values with scaling factors.
* `Cslib.Electrical.Ibis.parse`: the reader.

## References

* [IBIS2025]: IBIS Open Forum, *IBIS (I/O Buffer Information Specification) Version 8.0*,
  ratified December 5, 2025, <https://ibis.org/ver8.0/ver8_0.pdf>; the sections cited above were
  read in that version.
-/

@[expose] public section

namespace Cslib.Electrical.Ibis

open Cslib.Electrical.Text (isBlank splitBy lines words lower isNumChar)

/-! ### Values -/

/-- The power of ten of a scaling factor (§3.2 item 8). -/
def scaleExp : Char → Option ℤ
  | 'T' => some 12 | 'G' => some 9 | 'M' => some 6 | 'k' => some 3 | 'm' => some (-3)
  | 'u' => some (-6) | 'n' => some (-9) | 'p' => some (-12) | 'f' => some (-15)
  | _ => none

/-- Whether `c` differs from a scaling factor only in case. -/
def isCaseVariant (c : Char) : Bool := "tgKUNPF".toList.contains c

/-- The power of ten given by the letters after a number: the scaling factor of the first letter,
or `0` if it is not one; `none` if they are not all letters, start with a case variant of a
scaling factor, or start with `meg` in any case. -/
def unitScale? : List Char → Option ℤ
  | [] => some 0
  | c :: cs =>
    if !(c :: cs).all Char.isAlpha || (lower (c :: cs)).take 3 == "meg".toList then none
    else match scaleExp c with
      | some s => some s
      | none => if isCaseVariant c then none else some 0

/-- **A value** (§3.2 item 8): a number in the grammar of `Cslib.Electrical.Text.value?`,
without its SPICE suffixes, then optionally letters, whose first scales the number if it is a
scaling factor. -/
def value? (w : List Char) : Option ℚ := do
  let q ← Text.value? (w.takeWhile isNumChar)
  let s ← unitScale? (w.dropWhile isNumChar)
  pure (q * 10 ^ s)

/-- Whether a word is the reserved word `NA`, in any case. -/
def isNA (w : List Char) : Bool := ["NA", "Na", "nA", "na"].any (·.toList == w)

/-- A value, or the reason it is rejected. -/
def val (w : List Char) : Except String ℚ :=
  match value? w with
  | some q => .ok q
  | none => .error ("malformed value: " ++ String.ofList w)

/-- A table entry: `NA` (`none`) or a value. -/
def cell (w : List Char) : Except String (Option ℚ) :=
  if isNA w then .ok none else some <$> val w

/-! ### The data -/

/-- A quantity at the typical, minimum and maximum corners, with `none` for `NA`. -/
structure Corners where
  /-- The typical value. -/
  typ : ℚ
  /-- The minimum-corner value, if available. -/
  min : Option ℚ
  /-- The maximum-corner value, if available. -/
  max : Option ℚ
  deriving DecidableEq

/-- A row of a table: a voltage (current-voltage tables) or a time (waveforms), and the
typical, minimum and maximum currents or voltages, with `none` for `NA`. -/
structure TableRow where
  /-- The voltage or time. -/
  x : ℚ
  /-- The typical value. -/
  typ : Option ℚ
  /-- The minimum-corner value. -/
  min : Option ℚ
  /-- The maximum-corner value. -/
  max : Option ℚ
  deriving DecidableEq

/-- A ramp rate as written, the voltage change `dv` over the time `dt` (§6.1: an explicit
fraction, not reduced). -/
structure Slope where
  /-- The voltage change. -/
  dv : ℚ
  /-- The time. -/
  dt : ℚ
  deriving DecidableEq

/-- A ramp rate at the three corners. -/
structure SlopeCorners where
  /-- The typical ramp rate. -/
  typ : Slope
  /-- The minimum-corner ramp rate, if available. -/
  min : Option Slope
  /-- The maximum-corner ramp rate, if available. -/
  max : Option Slope
  deriving DecidableEq

/-- The `[Ramp]` data of a model. -/
structure Ramp where
  /-- `dV/dt_r`, the rising ramp rate. -/
  rise : Option SlopeCorners
  /-- `dV/dt_f`, the falling ramp rate. -/
  fall : Option SlopeCorners
  /-- `R_load`, the load of the ramp measurement (by §6.1 `50` ohms when absent). -/
  rLoad : Option ℚ
  deriving DecidableEq

/-- A subparameter of a waveform's test fixture (§6.1, Figure 18). -/
inductive FixtureParam where
  /-- `R_fixture`. -/
  | rFixture
  /-- `V_fixture`. -/
  | vFixture
  /-- `V_fixture_min`. -/
  | vFixtureMin
  /-- `V_fixture_max`. -/
  | vFixtureMax
  /-- `C_fixture`. -/
  | cFixture
  /-- `L_fixture`. -/
  | lFixture
  /-- `R_dut`. -/
  | rDut
  /-- `L_dut`. -/
  | lDut
  /-- `C_dut`. -/
  | cDut
  deriving DecidableEq

/-- The name of a fixture subparameter. -/
def FixtureParam.name : FixtureParam → String
  | .rFixture => "R_fixture" | .vFixture => "V_fixture" | .vFixtureMin => "V_fixture_min"
  | .vFixtureMax => "V_fixture_max" | .cFixture => "C_fixture" | .lFixture => "L_fixture"
  | .rDut => "R_dut" | .lDut => "L_dut" | .cDut => "C_dut"

/-- All fixture subparameters. -/
def FixtureParam.all : List FixtureParam :=
  [.rFixture, .vFixture, .vFixtureMin, .vFixtureMax, .cFixture, .lFixture, .rDut, .lDut, .cDut]

/-- The fixture subparameter with a given name. -/
def FixtureParam.ofName? (w : List Char) : Option FixtureParam :=
  FixtureParam.all.find? (·.name.toList == w)

/-- A fixture subparameter with its value. -/
structure FixtureValue where
  /-- The subparameter. -/
  param : FixtureParam
  /-- Its value. -/
  value : ℚ
  deriving DecidableEq

/-- Whether fixture values are as §6.1 requires: each subparameter at most once, with
`R_fixture` and `V_fixture` present. -/
def fixtureOk (fs : List FixtureValue) : Bool :=
  (fs.map (·.param)).Nodup && fs.any (·.param == .rFixture) && fs.any (·.param == .vFixture)

/-- A `[Rising Waveform]` or `[Falling Waveform]` table with its test fixture. -/
structure Waveform where
  /-- Whether this is a rising waveform. -/
  rising : Bool
  /-- The fixture subparameters, in the order written. -/
  fixture : List FixtureValue
  /-- The rows `t V(typ) V(min) V(max)`. -/
  table : List TableRow
  deriving DecidableEq

/-- The single-ended model types of §6.1 read here. -/
inductive ModelType where
  /-- `Input`. -/
  | input
  /-- `Output`. -/
  | output
  /-- `I/O`. -/
  | io
  /-- `3-state`. -/
  | threeState
  /-- `Open_drain`. -/
  | openDrain
  /-- `I/O_open_drain`. -/
  | ioOpenDrain
  /-- `Open_sink`. -/
  | openSink
  /-- `I/O_open_sink`. -/
  | ioOpenSink
  /-- `Open_source`. -/
  | openSource
  /-- `I/O_open_source`. -/
  | ioOpenSource
  /-- `Input_ECL`. -/
  | inputECL
  /-- `Output_ECL`. -/
  | outputECL
  /-- `I/O_ECL`. -/
  | ioECL
  /-- `3-state_ECL`. -/
  | threeStateECL
  /-- `Terminator`. -/
  | terminator
  deriving DecidableEq

/-- The name of a model type. -/
def ModelType.name : ModelType → String
  | .input => "Input" | .output => "Output" | .io => "I/O" | .threeState => "3-state"
  | .openDrain => "Open_drain" | .ioOpenDrain => "I/O_open_drain" | .openSink => "Open_sink"
  | .ioOpenSink => "I/O_open_sink" | .openSource => "Open_source"
  | .ioOpenSource => "I/O_open_source" | .inputECL => "Input_ECL" | .outputECL => "Output_ECL"
  | .ioECL => "I/O_ECL" | .threeStateECL => "3-state_ECL" | .terminator => "Terminator"

/-- All model types read here. -/
def ModelType.all : List ModelType :=
  [.input, .output, .io, .threeState, .openDrain, .ioOpenDrain, .openSink, .ioOpenSink,
    .openSource, .ioOpenSource, .inputECL, .outputECL, .ioECL, .threeStateECL, .terminator]

/-- The model type with a given name. -/
def ModelType.ofName? (w : List Char) : Option ModelType :=
  ModelType.all.find? (·.name.toList == w)

/-- A `[Model]`: a buffer's electrical description. -/
structure Model where
  /-- The model name. -/
  name : List Char
  /-- `Model_type`. -/
  modelType : ModelType
  /-- `C_comp`, the die capacitance. -/
  cComp : Corners
  /-- `[Voltage Range]`, the supply voltage, to which `[Pullup]` and `[POWER Clamp]` refer. -/
  voltageRange : Option Corners
  /-- `[Pulldown]`, the current-voltage table of the pulldown structure. -/
  pulldown : Option (List TableRow)
  /-- `[Pullup]`, referenced to the supply (`Vtable = Vcc - Voutput`). -/
  pullup : Option (List TableRow)
  /-- `[GND Clamp]`. -/
  gndClamp : Option (List TableRow)
  /-- `[POWER Clamp]`, referenced to the supply. -/
  powerClamp : Option (List TableRow)
  /-- `[Ramp]`. -/
  ramp : Option Ramp
  /-- The `[Rising Waveform]` and `[Falling Waveform]` tables, in the order written. -/
  waveforms : List Waveform
  deriving DecidableEq

/-- A pin's own package parasitics (`R_pin`, `L_pin`, `C_pin`), with `none` for `NA`, which
means the `[Package]` value. -/
structure PinPackage where
  /-- `R_pin`. -/
  r : Option ℚ
  /-- `L_pin`. -/
  l : Option ℚ
  /-- `C_pin`. -/
  c : Option ℚ
  deriving DecidableEq

/-- A row of `[Pin]`. -/
structure Pin where
  /-- The pin name. -/
  name : List Char
  /-- `signal_name`. -/
  signal : List Char
  /-- `model_name`: a model, or a reserved name such as `POWER`, `GND` or `NC`. -/
  model : List Char
  /-- The pin's own parasitics, for a row of six columns. -/
  package : Option PinPackage
  deriving DecidableEq

/-- The default package parasitics of `[Package]`. -/
structure Package where
  /-- `R_pkg`. -/
  r : Corners
  /-- `L_pkg`. -/
  l : Corners
  /-- `C_pkg`. -/
  c : Corners
  deriving DecidableEq

/-- A `[Component]`. -/
structure Component where
  /-- The component name: its words, joined by single spaces. -/
  name : List Char
  /-- `[Package]`. -/
  package : Package
  /-- The rows of `[Pin]`. -/
  pins : List Pin
  deriving DecidableEq

/-- A section of an IBIS file: a component or a model. -/
inductive Section where
  /-- A `[Component]` with its keywords. -/
  | component (c : Component)
  /-- A `[Model]` with its keywords. -/
  | model (m : Model)
  deriving DecidableEq

/-- The data of an IBIS file, in the subset read here. -/
structure IbisFile where
  /-- The version of `[IBIS Ver]`. -/
  version : List Char
  /-- The components and models, in the order written. -/
  sections : List Section
  deriving DecidableEq

/-- A reading: the file and a note for each keyword or subparameter ignored, in order. -/
structure Reading where
  /-- The data read. -/
  file : IbisFile
  /-- The ignored keywords and subparameters. -/
  notes : List String
  deriving DecidableEq

/-! ### Keywords -/

/-- The keywords recognised. -/
inductive Kw where
  /-- `[IBIS Ver]`. -/
  | ibisVer
  /-- `[End]`. -/
  | end_
  /-- `[Component]`. -/
  | component
  /-- `[Package]`. -/
  | package
  /-- `[Pin]`. -/
  | pin
  /-- `[Model]`. -/
  | model
  /-- `[Voltage Range]`. -/
  | voltageRange
  /-- `[Pulldown]`. -/
  | pulldown
  /-- `[Pullup]`. -/
  | pullup
  /-- `[GND Clamp]`. -/
  | gndClamp
  /-- `[POWER Clamp]`. -/
  | powerClamp
  /-- `[Ramp]`. -/
  | ramp
  /-- `[Rising Waveform]`. -/
  | risingWaveform
  /-- `[Falling Waveform]`. -/
  | fallingWaveform
  /-- `[File Name]` (ignored). -/
  | fileName
  /-- `[File Rev]` (ignored). -/
  | fileRev
  /-- `[Date]` (ignored). -/
  | date
  /-- `[Source]` (ignored). -/
  | source
  /-- `[Notes]` (ignored). -/
  | notes
  /-- `[Disclaimer]` (ignored). -/
  | disclaimer
  /-- `[Copyright]` (ignored). -/
  | copyright
  /-- `[Manufacturer]` (ignored). -/
  | manufacturer
  /-- `[Temperature Range]` (ignored). -/
  | temperatureRange
  /-- `[Model Spec]` (ignored). -/
  | modelSpec
  /-- `[Receiver Thresholds]` (ignored). -/
  | receiverThresholds
  /-- `[ISSO PU]` (ignored). -/
  | issoPu
  /-- `[ISSO PD]` (ignored). -/
  | issoPd
  /-- `[Composite Current]` (ignored). -/
  | compositeCurrent
  deriving DecidableEq

/-- The name of a keyword, as the specification writes it, without brackets. -/
def Kw.name : Kw → String
  | .ibisVer => "IBIS Ver" | .end_ => "End" | .component => "Component"
  | .package => "Package" | .pin => "Pin" | .model => "Model"
  | .voltageRange => "Voltage Range" | .pulldown => "Pulldown" | .pullup => "Pullup"
  | .gndClamp => "GND Clamp" | .powerClamp => "POWER Clamp" | .ramp => "Ramp"
  | .risingWaveform => "Rising Waveform" | .fallingWaveform => "Falling Waveform"
  | .fileName => "File Name" | .fileRev => "File Rev" | .date => "Date" | .source => "Source"
  | .notes => "Notes" | .disclaimer => "Disclaimer" | .copyright => "Copyright"
  | .manufacturer => "Manufacturer" | .temperatureRange => "Temperature Range"
  | .modelSpec => "Model Spec" | .receiverThresholds => "Receiver Thresholds"
  | .issoPu => "ISSO PU" | .issoPd => "ISSO PD" | .compositeCurrent => "Composite Current"

/-- A keyword in brackets, for messages. -/
def Kw.text (k : Kw) : String := "[" ++ k.name ++ "]"

/-- All keywords recognised. -/
def Kw.all : List Kw :=
  [.ibisVer, .end_, .component, .package, .pin, .model, .voltageRange, .pulldown, .pullup,
    .gndClamp, .powerClamp, .ramp, .risingWaveform, .fallingWaveform, .fileName, .fileRev, .date,
    .source, .notes, .disclaimer, .copyright, .manufacturer, .temperatureRange, .modelSpec,
    .receiverThresholds, .issoPu, .issoPd, .compositeCurrent]

/-- A keyword name up to case, with `_` read as a space (§3.2 items 1 and 7). -/
def normKw (n : List Char) : List Char := n.map fun c => if c == '_' then ' ' else c.toLower

/-- The keyword with a given name (between the brackets). -/
def Kw.ofName? (n : List Char) : Option Kw :=
  Kw.all.find? fun k => normKw k.name.toList == normKw n

/-- Whether a keyword is a text keyword, ignored anywhere (§4, §5). -/
def Kw.isText : Kw → Bool
  | .fileName | .fileRev | .date | .source | .notes | .disclaimer | .copyright
  | .manufacturer => true
  | _ => false

/-- Whether a keyword is ignored within a `[Model]`. -/
def Kw.isModelNote : Kw → Bool
  | .temperatureRange | .modelSpec | .receiverThresholds | .issoPu | .issoPd
  | .compositeCurrent => true
  | _ => false

/-- Whether a keyword is read within a `[Model]`. -/
def Kw.isModelData : Kw → Bool
  | .voltageRange | .pulldown | .pullup | .gndClamp | .powerClamp | .ramp | .risingWaveform
  | .fallingWaveform => true
  | _ => false

/-- Whether a keyword begins a section. -/
def Kw.opens : Kw → Bool
  | .component | .model => true
  | _ => false

/-! ### Lines -/

/-- Whether a character may occur in the text (§3.2 item 14). -/
def isAsciiChar (c : Char) : Bool :=
  (' ' ≤ c && c ≤ '~') || c == '\t' || c == '\r' || c == '\n'

/-- A line up to its comment character. -/
def stripComment (cc : Char) (l : List Char) : List Char := l.takeWhile (· != cc)

/-- A keyword line `[name]rest`, split into `name` and `rest`. -/
def bracket? : List Char → Option (List Char × List Char)
  | '[' :: cs =>
    match cs.dropWhile (· != ']') with
    | ']' :: rest => some (cs.takeWhile (· != ']'), rest)
    | _ => none
  | _ => none

/-- The characters that `[Comment Char]` may set (§4). -/
def commentChars : List Char := "!\"#$%&'()*,:;<>?@\\^`{|}~".toList

/-- The argument of a `[Comment Char]` line, given the text after the keyword and the current
comment character `cc`: blanks, then `c_char` with `c` allowed, then only blanks or a comment
started by `c` or `cc`, with or without a blank before it (§3.2 item 5). -/
def commentCharArg (cc : Char) (r : List Char) : Except String Char :=
  match r.dropWhile isBlank with
  | c :: rest =>
    if commentChars.contains c && rest.take 5 == "_char".toList &&
        (match (rest.drop 5).dropWhile isBlank with
          | [] => true
          | d :: _ => d == c || d == cc) then .ok c
    else .error "malformed [Comment Char]"
  | [] => .error "malformed [Comment Char]"

/-- A line of the text, after comments and blank lines are removed. -/
inductive Item where
  /-- A keyword line, with its arguments. -/
  | kw (k : Kw) (args : List (List Char))
  /-- A row: the words of any other line. -/
  | row (ws : List (List Char))

/-- The keyword with a given name, or why it is rejected. -/
def kwOf (n : List Char) : Except String Kw :=
  match Kw.ofName? n with
  | some k => .ok k
  | none =>
    if normKw n == "algorithmic model".toList then
      .error "IBIS-AMI ([Algorithmic Model]) is not supported: its models are executable code"
    else .error ("unsupported keyword: [" ++ String.ofList n ++ "]")

/-- The items of the lines, with comment character `cc`, where `seen` says whether a keyword has
been read and `ended` whether `[End]` has been read. A `[Comment Char]` line produces no item,
so it is checked here: it must come after the first keyword and before `[End]`. -/
def lex : Char → Bool → Bool → List (List Char) → Except String (List Item)
  | _, _, _, [] => .ok []
  | cc, seen, ended, l :: ls =>
    match bracket? l with
    | some (n, r) =>
      -- Handle `[Comment Char]` inline because it updates `cc` for subsequent lines.
      if normKw n == "comment char".toList then
        if !seen then .error "[Comment Char] before [IBIS Ver]"
        else if ended then .error "text after [End]"
        else do
          let c ← commentCharArg cc r
          lex c seen ended ls
      else do
        -- Strip any inline comment after the keyword brackets before splitting arguments.
        let r' ← match bracket? (stripComment cc l) with
          | some (_, r') => .ok r'
          | none => .error "malformed keyword line"
        let k ← kwOf n
        let is ← lex cc true (ended || k == .end_) ls
        pure (.kw k (words r') :: is)
    | none =>
      -- Non-keyword line: reject unclosed `[` at column 1, drop blanks, emit rows.
      let l' := stripComment cc l
      if l'.head? == some '[' then .error "malformed keyword line"
      else match words l' with
        | [] => lex cc seen ended ls
        | ws => do
          let is ← lex cc seen ended ls
          pure (.row ws :: is)

/-- A keyword with its arguments and its rows. -/
structure Block where
  /-- The keyword. -/
  kw : Kw
  /-- The words after the keyword. -/
  args : List (List Char)
  /-- The rows up to the next keyword. -/
  rows : List (List (List Char))

/-- The blocks of the items, and the rows before the first keyword. -/
def group : List Item → List (List (List Char)) × List Block
  | [] => ([], [])
  | .row r :: is => match group is with
    | (rs, bs) => (r :: rs, bs)
  | .kw k a :: is => match group is with
    | (rs, bs) => ([], ⟨k, a, rs⟩ :: bs)

/-- The blocks before `[End]`, which must be the last block and have no arguments or rows. -/
def untilEnd : List Block → Except String (List Block)
  | [] => .error "missing [End]"
  | b :: bs =>
    if b.kw == .end_ then
      if bs.isEmpty && b.args.isEmpty && b.rows.isEmpty then .ok [] else .error "text after [End]"
    else (b :: ·) <$> untilEnd bs

/-- The sections of the blocks: each `[Component]` or `[Model]` with the blocks up to the next
one, and the blocks before the first. -/
def sectionize : List Block → List Block × List (Block × List Block)
  | [] => ([], [])
  | b :: bs => match sectionize bs with
    | (pre, ss) => if b.kw.opens then ([], (b, pre) :: ss) else (b :: pre, ss)

/-! ### Rows -/

/-- The arguments of a subparameter row, without a leading `=`. -/
def dropEq (ws : List (List Char)) : List (List Char) :=
  if ws.head? == some ['='] then ws.tail else ws

/-- The arguments of the row named `n`, if there is one; an error if there are several. -/
def rowArgs (n : String) (rows : List (List (List Char))) :
    Except String (Option (List (List Char))) :=
  match rows.filter (·.head? == some n.toList) with
  | [] => .ok none
  | [r] => .ok (some (dropEq r.tail))
  | _ => .error ("repeated " ++ n)

/-- The arguments of the row named `n`, which must be present. -/
def needRow (n : String) (rows : List (List (List Char))) : Except String (List (List Char)) := do
  match ← rowArgs n rows with
  | some a => pure a
  | none => throw ("missing " ++ n)

/-- The note for a row: none if it is named by `known`, a note if by `ignored`, and an error
otherwise. -/
def rowNote (known ignored : List String) (r : List (List Char)) :
    Except String (Option String) :=
  let n := r.headD []
  if known.any (·.toList == n) then .ok none
  else if ignored.any (·.toList == n) then .ok (some ("ignored: " ++ String.ofList n))
  else .error ("unsupported row: " ++ String.ofList n)

/-- Check that every row is named by `known` or `ignored`, and return a note for each of the
latter. -/
def rowNotes (known ignored : List String) (rows : List (List (List Char))) :
    Except String (List String) :=
  List.reduceOption <$> rows.mapM (rowNote known ignored)

/-- `typ min max`, with `NA` allowed for the minimum and maximum. -/
def corners : List (List Char) → Except String Corners
  | [t, a, b] => do pure ⟨← val t, ← cell a, ← cell b⟩
  | _ => .error "expected typ min max"

/-- A table row `x typ min max`, with `NA` allowed but for `x`. -/
def tableRow : List (List Char) → Except String TableRow
  | [x, t, a, b] => do pure ⟨← val x, ← cell t, ← cell a, ← cell b⟩
  | _ => .error "expected a table row of four columns"

/-- A ramp rate `dv/dt`. -/
def slope (w : List Char) : Except String Slope :=
  match splitBy (· == '/') w with
  | [a, b] => do pure ⟨← val a, ← val b⟩
  | _ => .error ("malformed ramp rate: " ++ String.ofList w)

/-- A ramp rate or `NA`. -/
def slopeCell (w : List Char) : Except String (Option Slope) :=
  if isNA w then .ok none else some <$> slope w

/-- Ramp rates `typ min max`. -/
def slopeCorners : List (List Char) → Except String SlopeCorners
  | [t, a, b] => do pure ⟨← slope t, ← slopeCell a, ← slopeCell b⟩
  | _ => .error "expected typ min max"

/-- A single value. -/
def single : List (List Char) → Except String ℚ
  | [v] => val v
  | _ => .error "expected one value"

/-! ### Keywords' blocks -/

/-- The block of a keyword `k` among `bs`, if there is one; an error if there are several. -/
def once (k : Kw) (bs : List Block) : Except String (Option Block) :=
  match bs.filter (·.kw == k) with
  | [] => .ok none
  | [b] => .ok (some b)
  | _ => .error ("repeated " ++ k.text)

/-- A keyword whose data are rows only. -/
def noArgs (b : Block) : Except String Unit :=
  if b.args.isEmpty then .ok () else .error ("unexpected text after " ++ b.kw.text)

/-- A current-voltage table. -/
def table (b : Block) : Except String (List TableRow) := do
  noArgs b
  b.rows.mapM tableRow

/-- `[Voltage Range] typ min max`. -/
def voltageRange (b : Block) : Except String Corners := do
  if !b.rows.isEmpty then throw "unexpected rows under [Voltage Range]"
  corners b.args

/-- `[Ramp]`. -/
def ramp (b : Block) : Except String Ramp := do
  noArgs b
  let _ ← rowNotes ["dV/dt_r", "dV/dt_f", "R_load"] [] b.rows
  pure ⟨← (← rowArgs "dV/dt_r" b.rows).mapM slopeCorners,
    ← (← rowArgs "dV/dt_f" b.rows).mapM slopeCorners, ← (← rowArgs "R_load" b.rows).mapM single⟩

/-- A fixture row. -/
def fixtureRow (r : List (List Char)) : Except String FixtureValue :=
  match FixtureParam.ofName? (r.headD []) with
  | some p => do pure ⟨p, ← single (dropEq r.tail)⟩
  | none => .error "expected a fixture row"

/-- Whether a row is a fixture row. -/
def isFixtureRow (r : List (List Char)) : Bool := (FixtureParam.ofName? (r.headD [])).isSome

/-- A waveform: its fixture rows, then its table. -/
def waveform (rising : Bool) (b : Block) : Except String Waveform := do
  noArgs b
  let fs ← (b.rows.takeWhile isFixtureRow).mapM fixtureRow
  if !fixtureOk fs then throw "malformed waveform fixture"
  pure ⟨rising, fs, ← (b.rows.dropWhile isFixtureRow).mapM tableRow⟩

/-- The waveform of a block, if it is a waveform keyword. -/
def waveformOf (b : Block) : Except String (Option Waveform) :=
  match b.kw with
  | .risingWaveform => some <$> waveform true b
  | .fallingWaveform => some <$> waveform false b
  | _ => .ok none

/-- Notes for the ignored blocks among `bs`. -/
def blockNotes (bs : List Block) (ignored : Kw → Bool) : List String :=
  (bs.filter (ignored ·.kw)).map fun b => "ignored: " ++ b.kw.text

/-- Check that every block is allowed by `ok`. -/
def checkBlocks (bs : List Block) (ok : Kw → Bool) (ctx : String) : Except String Unit :=
  match bs.find? (!ok ·.kw) with
  | none => .ok ()
  | some b => .error (b.kw.text ++ " is not supported " ++ ctx)

/-- The rows of `[Model]` that are ignored. -/
def modelIgnoredRows : List String :=
  ["Polarity", "Enable", "Vinl", "Vinh", "Vmeas", "Cref", "Rref", "Vref", "Rref_diff",
    "Cref_diff"]

/-- A `[Model]` with its rows and the blocks of its section. The blocks are read as they are;
whether the model type needs `[Voltage Range]` or `[Ramp]` (§6.1) is not checked here but left to
the validation of #10799 milestone 2 (see the module documentation). -/
def readModel (args : List (List Char)) (rows : List (List (List Char))) (bs : List Block) :
    Except String (Model × List String) := do
  -- Validate the `[Model]` header, allowed sub-blocks, and ignored subparameter rows.
  let name ← match args with
    | [n] => pure n
    | _ => throw "[Model] takes one name"
  checkBlocks bs (fun k => k.isModelData || k.isModelNote || k.isText) "in a [Model]"
  let rn ← rowNotes ["Model_type", "C_comp"] modelIgnoredRows rows
  -- Parse required subparameters (`Model_type`, `C_comp`).
  let mt ← match ← needRow "Model_type" rows with
    | [t] => match ModelType.ofName? t with
      | some mt => pure mt
      | none => throw ("unsupported Model_type: " ++ String.ofList t)
    | _ => throw "malformed Model_type"
  let cc ← corners (← needRow "C_comp" rows)
  -- Parse optional single-occurrence sub-blocks and all waveform tables.
  let vr ← (← once .voltageRange bs).mapM voltageRange
  let pd ← (← once .pulldown bs).mapM table
  let pu ← (← once .pullup bs).mapM table
  let gc ← (← once .gndClamp bs).mapM table
  let pc ← (← once .powerClamp bs).mapM table
  let rp ← (← once .ramp bs).mapM ramp
  let ws ← bs.mapM waveformOf
  pure (⟨name, mt, cc, vr, pd, pu, gc, pc, rp, ws.reduceOption⟩,
    rn ++ blockNotes bs fun k => k.isModelNote || k.isText)

/-- `[Package]`. -/
def package (b : Block) : Except String Package := do
  noArgs b
  let _ ← rowNotes ["R_pkg", "L_pkg", "C_pkg"] [] b.rows
  pure ⟨← corners (← needRow "R_pkg" b.rows), ← corners (← needRow "L_pkg" b.rows),
    ← corners (← needRow "C_pkg" b.rows)⟩

/-- The parasitic columns named `hdr`, read from `cs`. -/
def pinPackage (hdr cs : List (List Char)) : Except String PinPackage := do
  let pick (n : String) : Except String (Option ℚ) :=
    match (hdr.zip cs).find? (·.1 == n.toList) with
    | some (_, w) => cell w
    | none => .error ("missing column " ++ n)
  pure ⟨← pick "R_pin", ← pick "L_pin", ← pick "C_pin"⟩

/-- A `[Pin]` row, under the parasitic column names `hdr`. -/
def pinRow (hdr : List (List Char)) : List (List Char) → Except String Pin
  | [n, s, m] => .ok ⟨n, s, m, none⟩
  | n :: s :: m :: cs =>
    if hdr.isEmpty then .error "pin row of six columns without R_pin L_pin C_pin" else
    if cs.length != 3 then .error "pin row of other than three or six columns" else do
    pure ⟨n, s, m, some (← pinPackage hdr cs)⟩
  | _ => .error "pin row of other than three or six columns"

/-- Whether `hdr` names the parasitic columns: empty, or `R_pin`, `L_pin`, `C_pin` in any
order. -/
def pinHeaderOk (hdr : List (List Char)) : Bool :=
  hdr.isEmpty || (hdr.length == 3 && hdr.contains "R_pin".toList &&
    hdr.contains "L_pin".toList && hdr.contains "C_pin".toList)

/-- `[Pin] signal_name model_name [R_pin L_pin C_pin]`. -/
def pins (b : Block) : Except String (List Pin) := do
  let hdr ← match b.args with
    | [] => pure []
    | s :: m :: hdr =>
      if s == "signal_name".toList && m == "model_name".toList && pinHeaderOk hdr then pure hdr
      else throw "malformed [Pin] columns"
    | _ => throw "malformed [Pin] columns"
  b.rows.mapM (pinRow hdr)

/-- A `[Component]` with its rows and the blocks of its section. -/
def readComponent (args : List (List Char)) (rows : List (List (List Char))) (bs : List Block) :
    Except String (Component × List String) := do
  if args.isEmpty then throw "[Component] without a name"
  checkBlocks bs (fun k => k == .package || k == .pin || k.isText) "in a [Component]"
  let rn ← rowNotes [] ["Si_location", "Timing_location"] rows
  let pk ← match ← once .package bs with
    | some b => package b
    | none => throw "missing [Package]"
  let ps ← match ← once .pin bs with
    | some b => pins b
    | none => throw "missing [Pin]"
  pure (⟨[' '].intercalate args, pk, ps⟩, rn ++ blockNotes bs Kw.isText)

/-- A section. -/
def readSection (s : Block × List Block) : Except String (Section × List String) :=
  match s.1.kw with
  | .component => (fun (c, n) => (.component c, n)) <$> readComponent s.1.args s.1.rows s.2
  | .model => (fun (m, n) => (.model m, n)) <$> readModel s.1.args s.1.rows s.2
  | _ => .error "not a section"

/-- The IBIS versions: §4 allows "1.1... 8.0"; the versions in that range are those of §2. -/
def versions : List (List Char) :=
  ["1.1", "2.0", "2.1", "3.0", "3.1", "3.2", "4.0", "4.1", "4.2", "5.0", "5.1", "6.0", "6.1",
    "7.0", "7.1", "7.2", "8.0"].map String.toList

/-- The reading of the blocks of a file. -/
def readBlocks (bs : List Block) : Except String Reading := do
  match bs with
  | ⟨.ibisVer, [v], []⟩ :: rest =>
    if !versions.contains v then throw ("unsupported IBIS version: " ++ String.ofList v)
    let body ← untilEnd rest
    let (pre, secs) := sectionize body
    checkBlocks pre Kw.isText "before the first [Component] or [Model]"
    let rs ← secs.mapM readSection
    pure ⟨⟨v, rs.map (·.1)⟩, blockNotes pre Kw.isText ++ rs.flatMap (·.2)⟩
  | _ => throw "the file must start with [IBIS Ver] and a version"

/-- **The reader**: the reading of an IBIS text, or the reason it is rejected. -/
def parse (s : String) : Except String Reading := do
  if !s.toList.all isAsciiChar then throw "non-ASCII or control character"
  let is ← lex '|' false false (lines s.toList)
  let (pre, bs) := group is
  if !pre.isEmpty then throw "text before [IBIS Ver]"
  readBlocks bs

end Cslib.Electrical.Ibis
