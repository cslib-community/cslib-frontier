# Specification language for certified circuits (reference, first draft)

This is the reference for the specification language of issue #10797: the TOML files that state
what a circuit must do, and that `certify` checks against the designer's own netlist. It is the
specification that the reader of #10797 milestone 1 implements. **Nothing in this document is
implemented yet** except the checkers it names; the reader, `Spec`, `Satisfies` and `certify`
do not exist on `main`.

Contents:

1. [Status markers](#1-status-markers)
2. [Purpose and trust](#2-purpose-and-trust)
3. [The TOML subset](#3-the-toml-subset)
4. [Quantities and conventions](#4-quantities-and-conventions)
5. [Sections](#5-sections)
6. [Assertion kinds](#6-assertion-kinds)
7. [Results and the report](#7-results-and-the-report)
8. [Later additions (not yet specified)](#8-later-additions-not-yet-specified)
9. [Worked examples](#9-worked-examples)
10. [Open questions](#10-open-questions)

## 1. Status markers

Every field and kind carries one of these markers.

- **Specified.** Fixed by this reference. The reader of milestone 1 accepts it, the meaning is
  defined in milestone 2, and the check is dispatched in milestones 3 and 4. Not implemented.
- **Checker on `main`: `Name`.** A checker or soundness theorem with this Lean name is on `main`.
  The spec reader and the dispatch to it are still to be written.
- **Checker in #n (open): `Name`.** The checker is in an open pull request and may change.
- **No checker yet.** The meaning is specified here, but nothing certifies it yet.
- **Open question Qn.** A choice this draft makes provisionally or leaves open; all are listed in
  [§10](#10-open-questions).
- **Not yet specified.** A later addition, sketched in [§8](#8-later-additions-not-yet-specified).
  The reader rejects it until a later draft fixes it.
- **Reserved (rejected).** The name is kept for a field or kind whose meaning is not yet settled
  (for example because its subject has no syntax yet, Q10). The reader rejects it with a message
  naming the open question, exactly as it rejects an unknown name.
- **Provisional.** A rule this draft fixes so that the meaning is complete, but which the
  maintainers have not yet decided; the open question that may change it is named.

A checker named in these markers is a checker of a **rational model** (a `RatLTI`, a box of
matrices, a list of points). The bridge from the spec's netlist, with its terminations and edits,
to that model is part of #10797 milestone 4 and does not exist yet for most kinds; where a bridge
exists on `main`, the kind names it. Until a bridge exists, a passing check establishes the claim
for the model or netlist text it was run on, not yet for the spec's own reading of the netlist.

Lean names are given without the `Cslib.` prefix where the namespace is clear (`RatLTI.gainLe` is
`Cslib.LinearAlgebra.RatLTI.gainLe`; `Text.parse` is `Cslib.Electrical.Text.parse`).

## 2. Purpose and trust

### The statement

A spec, a netlist and a certificate bundle are to give one theorem:

```lean
theorem certify_sound (N : SpiceNetlist) (spec : Spec) (certs : Certs) :
    N.certify spec certs = true → spec.assumptions.Hold N → N.Satisfies spec
```

- `N` is the netlist text the designer already has, read by the library's netlist readers
  (`Text.parse`, and `Text.parseHier` for `.subckt` and `.include`; the synchronous digital text
  of #10808 for digital parts).
- `N.Satisfies spec` is the conjunction of the meanings in this document: each claimed
  assertion, over its parameter box; each variant claim; each `[[required]]`, `[[minimal]]` and
  `[[alternates]]` claim. It is defined on `N`'s own semantics, not on a linearization or an
  extracted model; those are proof devices connected to `N` by bridge theorems (#10797
  milestone 4).
- `spec.assumptions.Hold N` is the conjunction of the entries of `[assumptions]` and `[models]`,
  read on `N` and on every edited netlist that a variant, `[[required]]` or `[[alternates]]`
  entry produces from `N` (the same entries, with their patterns matched in the edited netlist).
  They are hypotheses of the theorem and are never certified.
- `certify` is a checker. An untrusted generator produces `certs`; `certify` runs the library's
  checkers on them in the kernel (`decide +kernel` or kernel reduction). It never runs compiled
  code that the theorem depends on: no `native_decide`, `implemented_by` or `ofReduceBool`.

### What is trusted

- **The Lean kernel** and the definitions of `Satisfies`.
- **The readers.** The spec reader, the netlist readers and the readers of any data file. Each
  is total, reduces in the kernel and has a printer with a round-trip theorem, so the theorem is
  about the files' text and no unverified parser stands between the text and the statement.
- **The netlist's models.** That the netlist's elements and `.model` cards describe the hardware
  is the same assumption as in any simulation. `[models]` states where each model is trusted.
- **The assumptions** in `[assumptions]`, printed in full by the report.

The generator of certificates, the floating-point tools that guided a design, and the tooling
that prints the report are not trusted.

### The spec file and its reader

A spec is a UTF-8 text file in a documented subset of TOML 1.0 ([§3](#3-the-toml-subset)),
usually next to the netlist. Every accepted spec is valid TOML, so standard tools can read and
lint it, but the theorem is about the library's own reader, not about any TOML library.

- **Reader** (specified): `Spec.parse : String → Except String Spec`, total and kernel-reducible,
  in the style of `Text.parse`. Every rejection is a message naming the line, and the unknown
  key, kind or feature where there is one.
- **Printer** (specified): `Spec.print : Spec → String`, writing a normal form (fixed section
  order, one key per line, quantities in their written form).
- **Round trip** (specified): `Spec.parse_print : s.isPrintable → Spec.parse (Spec.print s) = .ok s`,
  as `Text.parse_print` is for netlist text (#8976, #8977). As there, this is one direction: a
  file with comments or another layout parses to the same `Spec` but does not print back to the
  same text.

## 3. The TOML subset

### Accepted

- **Comments** from `#` to the end of the line, outside strings. Blank lines. Spaces and tabs.
  Line ends `LF` or `CRLF`.
- **Tables** `[name]` and **arrays of tables** `[[name]]`, at the top level only. The section
  names are those of [§5](#5-sections).
- **Keys**: bare keys (`A-Z a-z 0-9 _ -`) and basic-string keys (`"…"`), one per line.
- **Strings**: basic strings `"…"` with the escapes `\"`, `\\`, `\n`, `\t`, `\uXXXX` and
  `\UXXXXXXXX`; literal strings `'…'`. Single-line only.
- **Booleans**: `true`, `false`.
- **Integers**: decimal, optionally signed, without `_` separators. Used only for counts
  (`slots`, `reactive_elements`, `terms`). Every physical value is a quantity string.
- **Arrays** `[…]`, which may span lines and may end with a comma.
- **Inline tables** `{ k = v, … }`, on one line, without a trailing comma (as TOML 1.0 requires).

### Rejected, with a message

- **Floats**, including `inf` and `nan`. Physical values are quantity strings, read exactly
  ([§4](#4-quantities-and-conventions)); a float in a spec is always an error.
- **Datetimes** (offset, local, date-only and time-only).
- **Multi-line strings** (`"""…"""`, `'''…'''`).
- **Dotted keys** (`a.b = 1`) and **dotted table headers** (`[parameters.R]`): write an inline
  table instead. This keeps one place in the file for every value.
- **Hexadecimal, octal and binary integers**, and integers with `_`.
- **Unknown sections, kinds and fields.** The message names them. There are no extension keys.
- What TOML itself forbids: duplicate keys, a table defined twice, mixed-type redefinition.

### Names and references

- **Entry names** (`name` of assertions and variants) match `[A-Za-z0-9_-]+` and are unique
  across all `[[assert]]` and `[[variant]]` entries. Other entries refer to them by name.
- **Element, node and subcircuit names** are written as in the netlist and matched exactly
  (case-sensitive), as `Text.loopText` matches element names. Hierarchical names use `/`
  (`X1/C3`), which the netlist text accepts in names.
- **Patterns.** Where a field says "pattern", `*` matches any run of name characters, including
  `/`. A pattern that matches nothing is rejected. No other glob syntax.
- **Port names** are the keys of `[ports]`.

### Empty and reversed domains

A claim quantified over an empty set, or a conjunction over an empty list, would hold for no
reason. The reader therefore rejects, with a message (specified):

- an interval `[lo, hi]` with `lo > hi`: bands, time windows, `range`, `tolerance`, the factors
  of `factors` and the rows of `mask`; and a factor with `1 + lo ≤ 0` (a nonpositive value);
- a frequency or time interval that lies outside `[0, inf]`, and a `[models]` range with
  `valid_from > valid_up_to`;
- an empty array where the field lists what a claim is about or quantifies over: `asserts`,
  `breaks`, `part`, `changes`, `options`, `mask`, `ports` of `passivity` and `reciprocity`,
  `elements`, `each`, `registers`, `devices`, `from` and `to` of `noninterference`, and `of`;
- a pattern or name list that matches nothing, in `N` or in the edited netlist it is read in;
- a stimulus bound of zero (`amplitude_at_most`, `at_most` of an envelope), which leaves only
  the zero input;
- an integer count below `1` (`slots`, `window`, `cumulative_over`, `reactive_elements`,
  `at_least` of `trace_count`), and an advantage outside `(0, 1)` ([`trace_count`](#trace_count));
- a kind with none of its bound fields (for example a `gain` assertion with no bound);
- `reciprocity` with fewer than two ports (there is no pair `i ≠ j`);
- a negative magnitude bound: `at_most`, `at_least`, `ripple_db` below `0 dB`, the rows of
  `mask`, `within`, `gain_at_most`, and the bounds of `peak` and `attenuation`. A linear bound
  on a magnitude is a nonnegative rational; for `gain_at_most` this also keeps the squared test
  `g² I - Sᴴ S ⪰ 0` equal to the stated `‖S v‖ ≤ g ‖v‖`, which a negative `g` would not be;
- a dimensionless `gain_margin.at_least` that is not positive (`1 / g` must be defined); a level
  in dB is always a positive factor.

Some empty domains are only known once the data or the netlist is read, so `certify` rejects them
with a message, as it rejects a claim outside a model's range ([`[models]`](#models)), instead
of passing them:

- a Touchstone claim (`data` of `passivity` or `reciprocity`) whose `band`, or the whole file
  when no band is given, contains none of the file's listed frequencies; a file with no points;
  a `reciprocity` file with one port.

A one-point interval (`lo = hi`) is accepted. Two quantifiers are allowed to be empty because
that is their meaning: a `phase_margin` claim on a loop with no gain crossover holds (the margin
is infinite), and so does a finite `gain_margin` claim with no phase crossover; `"inf"` claims
the latter explicitly.

## 4. Quantities and conventions

### Quantity strings

Every physical value is a TOML string (specified):

```
quantity  ::= number | number "%" | ratio | number " " unit | "inf"
number    ::= [sign] digits ["." digits] [("e" | "E") [sign] digits]
ratio     ::= [sign] digits "/" digits                 (dimensionless; denominator nonzero)
unit      ::= [prefix] symbol
prefix    ::= "T" | "G" | "M" | "k" | "m" | "u" | "µ" | "μ" | "n" | "p" | "f"
symbol    ::= "Hz" | "rad/s" | "s" | "V" | "A" | "Ω" | "ohm" | "S" | "F" | "H" | "W" | "deg" | "dB"
```

Examples: `"1.04 MHz"`, `"10 us"`, `"12 mΩ"`, `"20 mS"`, `"1%"`, `"-40 dB"`, `"1/16"`,
`"45 deg"`, `"inf"`.

- **Exactly one space** separates the number from the unit. `"10us"` is rejected, so that a unit
  cannot be read as part of an exponent.
- **Prefixes are SI and case-sensitive**: `M` is `10⁶` and `m` is `10⁻³`. `u`, `µ` (U+00B5) and
  `μ` (U+03BC) all mean `10⁻⁶`. `dB` and `deg` take no prefix. A prefix before a symbol that does
  not take one, or an unknown symbol, is rejected with a message.
- **SPICE scale suffixes are not accepted** (`"1.04meg"`, `"10u"`). In SPICE `M` means milli; in
  SI it means mega. A spec only uses SI, so a value copied from a netlist must be rewritten
  (`2.2meg` becomes `"2.2 MΩ"`). See Q1.
- **`S` is the siemens** (conductance, admittance, and the gain from a voltage to a current).
  It is case-sensitive like the prefixes: `"20 mS"` is `2/100` siemens, while `s` is the second.
- **`inf`** is accepted in exactly these places, and rejected everywhere else: the upper end of
  a band or time window (including `[models].valid_up_to`), and `gain_margin.at_least`, where it
  means that there is no phase crossover. It is never a value that arithmetic is done on.

**Reading is exact.** The number is read by the same arithmetic as the netlist's value reader
`Text.value?` (sign, integer part, fraction, exponent), with no scale suffix, into `ℚ`. The prefix
multiplies by an exact power of ten, `%` divides by 100, and `p/q` is the rational `p/q`. So
`"1.04 MHz"` is exactly `1040000` hertz and `"1%"` is exactly `1/100`.

**Dimensions are checked.** Every field below lists its dimension, and a quantity with another
unit is rejected: a frequency field takes `Hz` or `rad/s`, a time field `s`, a resistance or
impedance field `Ω`, a conductance or admittance field `S`, a phase field `deg`, a level field
`dB`, and a dimensionless field a number, a ratio or a percentage. A frequency keeps its unit
tag: the reader never converts between hertz and radians per second, because that needs `π`.

### Conventions fixed by the language

- **Frequency.** Bands are written in hertz by default. The meaning evaluates the transfer
  function at `s = i ω` with `ω = 2 π f` and the real `π`. Certificates work in rad/s with
  rational band ends, so a checker must cover the converted band through a rational enclosure of
  `π`, as `CslibFrontierTests/AM62PxPDN.lean` does with `3.1415 < π < 3.1416`; at a band end
  where the design is tight this can leave a result undecided, never wrong. A value written in
  `rad/s` is used as `ω` directly.
- **Decibels are amplitude decibels.** A level `L dB` on a magnitude `m` (a gain, `|S_ij|`, a
  ratio of impedances) means `20 log₁₀ m = L`, that is `m = 10^(L/20)`. There are no power
  decibels in this draft. A future field about a power ratio `p` (delivered power, transducer
  gain) will be named for it and use `10 log₁₀ p`, which is the same number when `p = m²`.
  dB limits are decided exactly: `dbLe` and `dbGe` (`Cslib.LinearAlgebra.dbLe`) compare `|H|²`
  with `10^(L/10)` through integer powers, with no logarithm or rounding.
- **Magnitude, not magnitude squared.** Every linear limit on a gain, impedance or scattering
  entry bounds the magnitude `|H|`. Checkers that work with squares (`RatLTI.gainLe` takes `γ²`)
  square the limit; the spec never states `|H|²`.
- **Relative levels.** `reference = "dc"` divides by `|H(0)|` of the same transfer function, as
  in the "attenuation relative to the DC gain" reading of #10362. The assertion then also claims,
  at every point of its box, that `0` is not a pole of `H` and `H(0) ≠ 0`. Where `H(0) = 0` (a
  high-pass or band-pass response, or a DC block) or `H` has a pole at `0`, the relative bound is
  undefined and the assertion **fails**; the witness is the parameter point with the exact value
  of `H(0)` (or the pole), not a frequency in the band. Such a claim should be written with
  `reference = "absolute"`.
- **Overshoot is measured in the direction of the step.** For a response that starts at `y₀`
  and tends to `y∞ ≠ y₀`, with `d = sign (y∞ - y₀)`, the overshoot is
  `sup_{t ≥ 0} d (y(t) - y∞) / |y∞ - y₀|` and the undershoot is `sup_{t ≥ 0} d (y₀ - y(t)) / |y∞ - y₀|`.
  So "overshoot at most 5 %" means the response never passes the final value, in the direction it
  is moving, by more than 5 % of the step. This agrees with `StepBand.maxLe` used with
  `M = (1 + θ) y∞` for `y∞ > 0`, and fixes the sign for negative steps.
- **Settling** within `ε` by `t_s` means `|y(t) - y∞| ≤ ε` for every `t ≥ t_s` (`StepBand.settles`).
  `ε` may be absolute (with a unit) or relative (a percentage of `|y∞ - y₀|`).
- **Relative step quantities** (overshoot, undershoot, relative settling) divide by
  `|y∞ - y₀|`, so they are defined only for a response that starts at rest and converges to a
  different value. An assertion that uses one (specified):
  - must have `initial = "rest"`, so that `y₀` is the output at the operating point; with
    `initial = "any"` it is rejected;
  - is quantified over the **nonzero** steps of its class, `0 < |Δ| ≤ A`; the step `Δ = 0` is
    excluded from it, and the class with `A = 0` is rejected ([§3](#empty-and-reversed-domains));
  - also claims, for every such step and parameter point, that `y(t)` converges to a limit
    `y∞` and that `y∞ ≠ y₀`. A circuit whose output does not move fails the assertion.

  Absolute bounds (`at_most`, `at_least`, absolute settling) need none of this and keep the step
  class as written.
- **Port currents** flow into the port's `pos` terminal and out of its `neg` terminal, as in
  `Electrical.Port`. Port voltage is `v(pos) - v(neg)`.
- **Phase** is in degrees. A phase margin is `180° + ∠L` at a gain crossover, measured as
  `arg (-L)` with Mathlib's principal argument in `(-180°, 180°]`, without choosing a branch of
  `∠L` (`RatLTI.phaseMarginGe`).

## 5. Sections

A spec has the sections below, in this order when printed. Only `[design]` and at least one claim
(an `[[assert]]`, `[[variant]]`, `[[required]]`, `[[minimal]]` or `[[alternates]]` entry) are
required.

In the field tables, "req." means required, and a default of "—" means none.

### `[design]`

What the spec is about. Specified.

| Field | Type | Req. | Default | Meaning |
|---|---|---|---|---|
| `netlist` | string | yes | — | Path of the netlist file, relative to the spec file. |
| `format` | `"spice"` or `"digital"` | no | `"spice"` | `spice`: the netlist text of #8976/#8977 with `.subckt`/`.include` (`Text.parseHier`). `digital`: the synchronous gate-level text of #10808 (open). See Q2. |
| `top` | string | no | the top level | A `.subckt` to certify instead of the top level. |
| `title` | string | no | — | Printed in the report; not part of the statement. |
| `clock` | string | no | the common clock | Digital only. The clock net. #10808's netlists have one implicit clock, so the only accepted value today is its name. |
| `secret` | array of patterns | no | `[]` | Digital only. Inputs whose values must not influence the nets named by `noninterference` and `trace_count` claims. |
| `seed` | array of patterns | no | `[]` | Digital only. Inputs assumed random; their law is an entry of `[assumptions]`. |

### `[ports]` (new)

Named ports, the terminations that frequency and time claims assume, and reference impedances.
Specified. Frequency and time claims name ports, not bare nodes (#9678's requirement rows; #10004
for reference impedances).

Each key is a port name; its value is an inline table:

| Field | Type | Req. | Default | Meaning |
|---|---|---|---|---|
| `pos` | node name | yes | — | Positive terminal. |
| `neg` | node name | no | `"0"` | Negative terminal (ground by default). |
| `drive` | `"voltage"` or `"current"` | no | `"voltage"` for a source port | Makes the port a **source port** (below): a voltage source in series with `source_impedance`, or a current source in parallel with it. |
| `source_impedance` | resistance, `"open"` or `"short"` | no | `"short"` for voltage, `"open"` for current | Also makes the port a source port. `"open"` with a voltage drive and `"short"` with a current drive are rejected (the source could not drive the port). |
| `load` | resistance, `"open"` or `"short"` | no | `"open"` | Only for a **load port**; rejected together with `drive` or `source_impedance`. |
| `measure` | `"voltage"` or `"current"` | no | `"voltage"` | The signal read when the port is an output (below). |
| `z0` | positive resistance | no | `"50 Ω"` | Reference impedance for scattering parameters. Never attached to the circuit (below). |

#### The terminated netlist of a claim

Every frequency, time and DC claim is about a **terminated netlist** `N_a`, built from `N` and
`[ports]` as follows (specified):

- **Source ports and load ports.** A port that sets `drive` or `source_impedance` is a source
  port; every other port is a load port.
- **Passive termination.** Each port has one: for a load port its `load`; for a source port the
  source with value zero, which leaves `source_impedance` across the port (a short for an ideal
  voltage source, an open circuit for an ideal current source).
- **Ports that are not the claim's input** carry their passive termination. This includes the
  output port: the `50 Ω` load at a measured output is attached, and the output is read across it.
  So "stable" always has a termination, as #9678 requires: a circuit can be stable with a port
  shorted and unstable with it open.
- **The input port** (`from`) must be a source port, and carries its source with value `u`: a
  voltage source `u` in series with `source_impedance`, or a current source `u` in parallel with
  it. `u` is the claim's input signal (the stimulus).
- **Input equal to output** (`from = to`, for example the voltage at a driven port): the port
  carries only its source, not a load, and the output is read at the port's own terminals
  `pos`, `neg`, on the netlist side of `source_impedance`.
- **What `measure` reads.** `"voltage"`: the port voltage `v(pos) - v(neg)`. `"current"`: the
  port current of [§4](#conventions-fixed-by-the-language) and `Electrical.Port`, which enters
  `N` at `pos` and leaves it at `neg`. At a loaded output this is minus the current through the
  load (for a resistive load `R`, `-v / R`); at a driven port it is the current the source
  delivers into `N`. A current read at a port whose termination in the claim is open is
  rejected: it is identically zero.
- **No input (zero drive).** Kinds without an input port (`stability`, `dc_operating_point`,
  `operating_region`, and `impedance`, `passivity` and `reciprocity` for their unlisted ports)
  give every port its passive termination.
- **Immittance kinds.** `impedance`, `passivity` and `reciprocity` attach nothing at the ports
  they list. Those ports are where the port voltages `V` and currents `I` are related, as in
  `Netlist.withPorts`, and the claim is about that relation (`Z` with `V = Z I`, or `Y`).
- **The netlist's own sources (provisional, Q3).** The independent sources in `N` keep their DC
  values in every claim, so they set the operating point. A kind that reads the response to the
  input (`gain`, `step`, `peak`, `attenuation`, the margins) reads the deviation from the
  response with `u = 0`. For a linear netlist this is the response to the port source alone,
  so the transfer function does not depend on `N`'s own sources. The `ac` values of `N`'s
  sources are ignored.
- **Probes (provisional, Q3).** The `.probe` lines of `N` are ignored; outputs come only from
  `[ports]`.
- **Units of a transfer function.** The input is in V (voltage drive) or A (current drive), the
  output in V or A, so a gain is dimensionless, in `Ω` or in `S`.
- Terminations other than a resistance, open or short (a one-port subcircuit, a frequency-
  dependent load) are not yet specified.

**Status: no bridge yet.** `Netlist.withPorts` (`Port.lean`, on `main`) adds only an ideal current
drive of arbitrary value at each port; it is the construction behind the immittance kinds
(`portForm?`), not the terminated netlist above, and it attaches no source impedance and no load.
Today a checker's theorem is about a netlist text that already contains the terminations as
lines: the TIDA-060021 board text `boardText` has the generator `V1` with `RS`, the load `RLOAD`
and `.probe v out`. The construction of `N_a` from `N` and `[ports]`, and the theorem that it
is the text the checkers read, are planned (#10797 milestone 4). Until then a pass on such a
text is evidence for the claim, and the claim itself is provisional.

#### Reference impedances and scattering parameters

Kinds that read a scattering matrix (`passivity` and `reciprocity` with `form = "scattering"`)
use the following convention (specified):

- **The matrix.** For the listed ports, with port voltages `V` and port currents `I` as above,
  the incident and reflected waves are `a = V + z0 I` and `b = V - z0 I`, and `S` is the matrix
  with `b = S a` (`SatisfiesScattering`, `Scattering.lean`, on `main`). For an impedance matrix
  `Z` this is `S = (Z - z0 1)(Z + z0 1)⁻¹` (`scatteringOfImpedance`), defined where
  `Z + z0 1` is invertible. The power-wave factor `1 / (2 √z0)` scales `a` and `b` alike and does
  not change `S`.
- **Reference, not termination.** `z0` is not attached to the circuit. The listed ports carry
  none of their `load`, `drive` or `source_impedance`; `Z` is the immittance of `N` at those
  ports, with every unlisted port at its passive termination. A user's load therefore changes `S`
  only when it sits on an unlisted port.
- **One reference impedance.** `z0` is a positive resistance (`"open"`, `"short"`, zero and
  negative values are rejected). All ports listed by one scattering claim must have the same
  `z0`, as `SatisfiesScattering` has one `z0` for all ports. Different reference impedances per
  port need the power-wave normalization, which does change `S`; they are not yet specified
  (Q15).
- **Data.** A Touchstone file carries its own reference impedance, which the data kinds use;
  `z0` does not apply to it.

#### Overrides

An assertion's `port_overrides` field is a table of the same shape as `[ports]`, keyed by port
name, whose fields replace the declared ones for that assertion only. It may not change a port
from a load port into a source port or back, and may not add a port. The field is named
`port_overrides` so that it does not collide with the `ports` field of `passivity` and
`reciprocity`, which selects ports.

### `[parameters]`

Operating parameters: component tolerances, supply boxes and load envelopes (#10449). Every
assertion is quantified over the box they declare. Specified, following #10990's tolerance
declarations (`NetlistTolerance.lean`, open: `ToleranceDecl`, `ToleranceDecl.Admits`,
`ToleranceDecl.substitute`, `ToleranceDecl.Declared`).

Each key is a parameter name; its value is an inline table.

| Field | Type | Req. | Default | Meaning |
|---|---|---|---|---|
| `elements` | array of names, or of `{ name, coefficient }` | one of `elements`, `each` | — | **Shared parameter.** One value `x` sets every listed element: element `n` with coefficient `k` gets `k x`. The default coefficient is `1`. |
| `each` | array of names or patterns | one of `elements`, `each` | — | **Independent parameters.** One parameter per matched element, named `key/element`, all with this entry's range. |
| `range` | `[lo, hi]` | one of `range`, `tolerance` | — | The values `x` may take, absolute, with the elements' unit. |
| `tolerance` | dimensionless, or `[lo, hi]` | one of `range`, `tolerance` | — | Relative to the nominal value: `"1%"` is `[-1 %, +1 %]`; `["-20%", "10%"]` is asymmetric. |
| `factors` | array of dimensionless `[lo, hi]` | no | `[]` | Further relative factors, multiplied in: the value is `nominal · (1 + t) · Πᵢ (1 + fᵢ)`. |
| `variation` | `"fixed"` or `"time_varying"` | no | `"fixed"` | Whether the value is fixed but unknown, or may change with time inside its range. |

- **Nominal values are the netlist's.** With `tolerance`, the nominal value of each element is its
  value in the netlist text; with coefficients, the netlist must be the instance at a nominal `x`
  in the range (`ToleranceDecl.Declared`: each declared name names exactly one resistor,
  capacitor or inductor, no name is declared twice, ranges and coefficients are positive). This
  is checked by the reader. Sources (supply voltages, load currents) may also be parameters; see
  `drives` in Q4.
- **Derived ranges.** A tolerance and a DC-bias derating multiply:
  `C = C₀ (1 + t)(1 - d)` with `t ∈ [-20 %, +10 %]` and `d ∈ [0, 30 %]` is written
  `tolerance = ["-20%", "10%"], factors = [["-30%", "0%"]]`. The reader computes the range of the
  product exactly: each factor is positive and the product is monotone in each, so its range is
  the interval between the products of the ends. For this example it is `[0.56, 1.1] C₀`, which is
  #10990's `capFactor_range`. The individual factors are not kept, because only the product enters
  the netlist.
- **Fixed but unknown, or time-varying.** This changes which theorem applies (#9894, #9376).
  - `fixed`: one value for all time. Frequency kinds need it: a transfer function is defined
    only for fixed values. Example: `PolytopeLyapunovCert.isExponentiallyStable_of_checkBox`
    proves stability for every fixed point of a box.
  - `time_varying` (provisional, Q16): any path `θ(t)` that stays in the range at every
    `t ≥ 0`. Only kinds whose meaning is defined for time-varying circuits accept it
    (`stability`, `step` with an envelope certificate, `peak`); a frequency kind over a
    time-varying parameter is rejected with a message. The claim is about every **solution that
    exists** on `[0, ∞)` for the path (continuous, with the right derivative the equations
    give); it does not claim that a solution exists for every path. This is what the cited
    theorem proves: `PolytopeLyapunovCert.exists_norm_le_exp_of_checkBox` bounds
    `‖x(t)‖ ≤ M e^{-α t} ‖x(0)‖` for every path in the box and every such solution of
    `ẋ = A(θ(t)) x`, through a common Lyapunov matrix. It is a theorem about the matrix family
    `A(θ)`; how a netlist element with a time-varying value enters the circuit equations
    (`i = C v'` or `i = (C v)'`) is not yet defined, and no bridge from a netlist to `A(θ)`
    exists, so `time_varying` claims are provisional.
- **The box of an assertion.** The parameter space has one coordinate per declared parameter
  (one per matched element for `each`). The box `B_a` of an assertion `a` is the product of the
  ranges after its overrides; a coordinate whose parameter `a` does not range over is fixed at
  its nominal value, and with `parameters = "nominal"` the box is the single nominal point.
  An assertion holds when its meaning holds at **every** point of `B_a` (every combination of
  parameter values, chosen independently). The `fails` claims of variants are defined in
  [`[[variant]]`](#variant).
- **Overrides.** An assertion's `parameters` field is either the string `"nominal"` (the
  netlist's values, no box) or a table keyed by declared parameter names whose fields replace
  the declared ones for that assertion only (as in #10797's `step` sketch). A table may not
  introduce a parameter that `[parameters]` does not declare (Q5).

### `[assumptions]`

What SPICE cannot express, stated as hypotheses of `certify_sound`. Never certified, always
printed. Specified as a closed list of entry names; the meaning of each entry is a predicate on
`N` and its environment that milestone 2 defines.

| Entry | Fields | Meaning |
|---|---|---|
| `seed` | `law` (`"uniform"`), `independent_of` (array of patterns) | The `[design].seed` inputs are uniformly distributed and independent of the listed inputs (#11009). |
| `entropy` | `inputs` (patterns), `law` (`"uniform"`), `independent_of`, `rate` (per cycle, dimensionless) | Bits injected at the listed inputs are uniform and independent of each other, of the seed and of the listed inputs, at the stated rate (#11009 milestone 2, entropy injection). |
| `leakage` | `model` (`"per_cycle"`), `dummy_cycles` (`"indistinguishable"`) | The leakage model of #10769 and #11009 milestone 5: each cycle leaks a deterministic function of its values plus noise of the declared `noise` model; dummy cycles leak like real ones. |
| `noise` | `model` and its parameters (below) | The noise model behind statistical claims. Specified; theorems planned in #10769 milestone 4b. |
| `timing` | `setup`, `hold`, `propagation` (times), `cells` (patterns) | Datasheet timing of the listed cells holds at the clock of `[design]`. |
| `cell_library` | `file` (path), `cells` (patterns) | The logic functions of the listed cells are those of the declared library, for ICs without a logic model in SPICE (#10766 milestone 6a). |

- **`noise`** chooses the noise model; each model has its own fields:

  | `model` | Fields | Meaning |
  |---|---|---|
  | `"gaussian_floor"` | `sd` (the output's unit, positive), `port` (port name, optional) | Every sample observed at the port carries Gaussian noise of one variance `v ≥ sd²`, independent across samples and traces and independent of the secret. |
  | `"clt_bound"` | `inputs` (patterns: the dither), `independent` (boolean, must be `true`), `variance_at_least`, `third_moment_at_most` | The dither's contributions are independent with the stated moment bounds, so their sum is close to Gaussian by a Berry–Esseen-type bound. |
  | `"discrete_mixture"` | `inputs` (patterns: the dither), `law` (`"uniform"` or an array of ratios) | The dither's exact discrete law; the observation is the corresponding finite mixture. |

  `trace_count` uses the soundness theorem that matches the declared model, and the report
  names that theorem. Only `gaussian_floor` gives `trace_count` a meaning in this draft (#10866,
  open); `clt_bound` and `discrete_mixture` are specified as assumptions, and their theorems are
  planned in #10769 milestone 4b.
- Entries for the operating point, averaging and acquisition are later additions
  ([§8](#8-later-additions-not-yet-specified)).
- An entry may carry `rationale` (free text), printed next to it.

### `[models]`

Where each model is trusted. Specified. Each key is a `.model` or `.subckt` name, or a single
element letter (`C`, `L`, `R`) meaning every element of that type outside any keyed subcircuit.

| Field | Type | Req. | Default | Meaning |
|---|---|---|---|---|
| `valid_up_to` | frequency | no | `"inf"` | Upper end of the band on which the model is trusted. |
| `valid_from` | frequency | no | `"0 Hz"` | Lower end. |
| `rationale` | string | no | — | Why; printed. |

- **Rejection, not certification.** An assertion whose band reaches outside a declared range of
  a model it uses is rejected by `certify` with a message naming the model. The claim is not
  certified about a model known to be wrong there.
- **Stop bands that reach `inf`** cannot be certified for any model with a finite
  `valid_up_to`. Q6 asks how a stop band should then be stated.
- **Time-domain claims** have no band; how a frequency range of validity restricts them is
  not yet specified (Q6).
- Validating a model (adding parasitics and showing the claims survive) is done with ordinary
  `holds` variants, as in #10797's `esl-check`.

### `[[assert]]`

One assertion: a property of the netlist, a box and a termination. Specified. The fields common
to every kind:

| Field | Type | Req. | Default | Meaning |
|---|---|---|---|---|
| `name` | entry name | yes | — | Unique; the key of its certificate. |
| `kind` | kind name | yes | — | One of [§6](#6-assertion-kinds). |
| `parameters` | `"nominal"` or table | no | the global box | Override of `[parameters]`. |
| `port_overrides` | table | no | `{}` | Override of `[ports]` ([Overrides](#overrides)). |
| `stimulus` | inline table | kind-dependent | kind-dependent | The class of inputs (below). |
| `uses` | array of entry names | no | `[]` | Assertions whose conclusions this one's certificate may use. |
| `claimed` | boolean | no | `true` | `false`: a reading only, used by other entries and not claimed of the design (Q7). |
| `precision` | inline table | no | kind-dependent | How hard the checker tries; never part of the statement. |
| `source` | string | no | — | Where the requirement comes from (a datasheet table, a page); printed. |
| `rationale` | string | no | — | Free text; printed. |
| `at` | — | — | — | Not yet specified: instances ([§8](#8-later-additions-not-yet-specified)). |

- **`uses`** names assertions that a statistical or composed certificate takes as inputs. It
  may name only claimed assertions, and the graph of `uses` must be acyclic, so the meaning of
  the spec is unchanged: those assertions are claimed anyway, and the certificate of this one
  may assume them. A used conclusion is available only where it is established (specified):
  - **Same netlist.** When the consumer `c` is checked on a netlist (`N`, or an edited `N'` of
    a variant, `[[required]]` or `[[alternates]]` entry), each used assertion `u` is read on that
    same netlist, with the transport of [`[[variant]]`](#variant). A certificate of `u` on `N`
    never justifies `c` on `N'`: an edit (a filter part removed, a value substituted, a box
    widened by the variant's `parameters`) changes what `u` says. The bundle therefore carries,
    for each edited netlist on which `c` is checked, a certificate of each used `u` there, keyed
    `<entry>/<u>`, where `<entry>` is the variant's name or the generated name of the
    `[[required]]` or `[[alternates]]` claim ([the bundle](#the-certificate-bundle)); without
    it `c` is undecided there, with the reason "used assertion not established on the edited
    netlist".
  - **Same domain.** `u`'s box, after its overrides and the transport, must contain `c`'s box,
    and `u`'s ports and terminations (`port_overrides` included) must be those that `c` reads.
    Each consuming kind lists the fields that must match (for `trace_count`: `from`, `to`,
    `initial`, the stimulus bound; [`trace_count`](#trace_count)). A mismatch makes `c`
    undecided, with the field named; it is not a failure of the design.
  - The checks above compare declarations; they are part of the consumer's checker, and like
    every check they are provisional where the netlist bridge is missing
    ([§1](#1-status-markers)).
- **`precision`** changes only whether a check decides, never what it means: a coarser precision
  can turn pass or fail into undecided, never pass into fail. Each kind lists the precision it
  reads. Q8 asks whether it belongs in the certificate bundle instead.

**Stimuli** (new). Specified. A closed list of input classes, written
`stimulus = { class = …, … }`:

| `class` | Fields | Inputs | Example source |
|---|---|---|---|
| `step` | `amplitude_at_most` (with the input's unit) | Every step `u(t) = Δ` for `t ≥ 0` with `\|Δ\| ≤` the bound, from the initial state below (only `Δ ≠ 0` for relative quantities, [§4](#conventions-fixed-by-the-language)). | #9894 R5 (a 10 MHz frequency step); #9372 step bands |
| `envelope` | `at_most` | Every input continuous on `[0, ∞)` with `\|u(t)\| ≤` the bound for all `t`. | #9376 milestone 6 (`\|i(t)\| ≤ I`); #10824 |
| `sinusoid` | `band`, `amplitude_at_most` | Every sinusoid of frequency in the band and amplitude at most the bound, in steady state. The default of the frequency kinds. | #8974 |
| `any` | — | Every input continuous on `[0, ∞)`. | #11041's differential-mode statements |

and, for every class except `sinusoid`, `initial`:

- `"rest"` (the default): the circuit starts at its operating point with the input at zero;
- `"any"`: every initial state;
- `"symmetric"`: every state invariant under a declared mirror symmetry (not yet specified;
  [§8](#8-later-additions-not-yet-specified)).

### `[[variant]]`

A claim about a changed copy of the netlist. Specified.

| Field | Type | Req. | Default | Meaning |
|---|---|---|---|---|
| `name` | entry name | yes | — | Unique. |
| `insert` | string or array of strings | no | `[]` | Netlist lines to add, read by the netlist reader. |
| `substitute` | inline table | no | — | `{ part, subckt }` replaces an instance's subcircuit; `{ part, value }` an element's value; `{ part, line }` its whole line. |
| `open` | array of element names | no | `[]` | Remove each element (multi-terminal parts leave their pins floating). |
| `short` | array of element names | no | `[]` | Replace each two-terminal element by a wire (merge its nodes). |
| `bypass` | inline table `{ parts, input, output }` | no | — | Remove the listed parts and wire `output` to `input`. |
| `expect` | `"holds"` or `"fails"` | yes | — | The claim. |
| `asserts` | array of entry names | no | every claimed assertion | The assertions the claim is about. |
| `strength` | `"witness"` or `"robust"` | no | `"witness"` | For `fails` only (below). |
| `parameters` | `"nominal"` or table | no | each assertion's own box | Replaces the `parameters` of every listed assertion (below). |
| `rationale` | string | no | — | Printed. |

- **Edits.** `open`, `short`, `bypass` and value changes are the edits of #10482 milestone 1,
  implemented in #10757 (on `main`, `NetlistEdit.lean`: `Text.Edit`, `Edit.text`,
  `Edit.parse_text`): the edited netlist is a printed text that `Text.parse` reads, so it
  shares the reader's round trip. The edits apply in the order `open`, `short`, `bypass`,
  `substitute`, `insert`. A variant with no edit is a claim about the design under a different
  box. #10757's edits act on nominal texts; the
  transport of the declarations below is specified here and has no implementation yet.
- **Transport of declarations to the edited netlist `N'`** (specified):
  - *Parameters.* A coordinate of the parameter space whose element is removed (`open`,
    `short`, `bypass`) or whose value or line is replaced by `substitute` is dropped from the
    box: a removed element has no value, and a substituted one has the value written in the
    variant, fixed. A shared parameter keeps its other elements. Elements added by `insert` or
    inside a substituted subcircuit are fixed at their written values.
  - *Ports.* Port terminals are node names, read in `N'`. A port whose terminal node no longer
    exists, or whose `pos` and `neg` become the same node (after `short` or `bypass`), makes the
    variant **rejected** by the reader, with a message; it is not a failure of the design.
  - *Elements named by assertions* (`loop` of the margins, `devices`, `registers`, `signal`,
    the keys of `[models]`) and patterns are read in `N'`. A named element that the edit
    removes, or a pattern that then matches nothing, makes the variant rejected.
  - *Assumptions* are read in `N'` as well ([§2](#the-statement)).
- **The box of each listed assertion.** Without a `parameters` field on the variant, each
  listed assertion keeps its own box `B_a` ([`[parameters]`](#parameters)), transported to `N'`.
  With the field, its value replaces each listed assertion's own `parameters` (it is applied to
  `[parameters]`, not on top of the assertion's override), so all listed assertions then share
  one box `B`.
- **Quantifiers.** Write `A` for the listed assertions and `a(θ)` for "the meaning of `a` holds
  for `N'_a` at the parameter point `θ`". Then:

  | `expect`, `strength` | Claim |
  |---|---|
  | `holds` | `∀ a ∈ A, ∀ θ ∈ B_a, a(θ)` |
  | `fails`, `witness` | `∃ a ∈ A, ∃ θ ∈ B_a, ¬ a(θ)`: some listed assertion fails at some point of its box |
  | `fails`, `robust` | `∀ θ ∈ B, ∃ a ∈ A, ¬ a(θ)`: at every point of the common box some listed assertion fails, possibly a different one at different points |

  `robust` requires one common box `B`: either the variant sets `parameters`, or every listed
  assertion has the same box after transport; otherwise the variant is rejected. The stronger
  reading `∃ a ∈ A, ∀ θ ∈ B, ¬ a(θ)` (one assertion fails on the whole box) implies this one; it
  is what a single-assertion whole-box certificate gives, and whether the language should also
  offer it is Q17. With one listed assertion the two readings agree.
- **`holds`** is certified like an assertion.
- **Ill-posed edited netlists.** An edited netlist whose terminated netlist is ill-posed (no
  operating point, an undetermined output, no unique response) violates every frequency and time
  assertion, because those assertions claim that the response is defined (#9678). #10757
  certifies such failures with DC ambiguity certificates
  (`Text.checkText_eq_false_of_checkDCAmbiguity`) and instability certificates.
- **Certificates** (#10482):

  | Strength | Certificate |
  |---|---|
  | `witness` | one assertion, one point, and a frequency or time where exact evaluation breaks the bound (#10482 milestone 2; checker on `main`: #10757) |
  | `robust` | a cover of the box by sub-boxes, each with an assertion and a whole-box violation certificate (#10449; #10482 milestone 3). No checker yet. |

### `[[required]]`

Shorthand for `fails` variants: removing a part breaks the design. Specified.

| Field | Type | Req. | Default | Meaning |
|---|---|---|---|---|
| `part` | element name, or array of names | yes | — | With an array, one claim per part. |
| `changes` | array of `"open"`, `"short"` | no | `["open"]` | One claim per change. Shorting is opt-in, so requiring a part does not silently also claim that shorting it breaks the design. |
| `strength` | `"witness"` or `"robust"` | no | `"witness"` | As for variants. |
| `breaks` | array of entry names | no | every claimed assertion | The changed netlist fails at least one of these. |
| `parameters` | `"nominal"` or table | no | each assertion's own box | As for variants. |
| `rationale` | string | no | — | Printed. |

Each (part, change) pair means exactly the variant
`{ open = [part] }` (or `short`) with `expect = "fails"`, `asserts = breaks` and the given strength.

### `[[minimal]]`

A lower bound on the number of reactive elements of **every** circuit meeting some assertions, in
any topology and with any values. Specified; no checker yet.

| Field | Type | Req. | Default | Meaning |
|---|---|---|---|---|
| `reactive_elements` | integer `n ≥ 1` | yes | — | Every circuit in the class that meets the listed assertions has at least `n` counted reactive elements. |
| `asserts` | array of entry names | yes | — | The assertions; usually `claimed = false` readings (Q7). Only `gain` assertions are accepted in this draft. |
| `op_amp_states` | `"excluded"` or `"included"` | yes | — | The counting convention, stated explicitly (below). |
| `rationale` | string | no | — | Printed. |

- **Meaning.** Let `K` be the class of lumped linear netlists of resistors, capacitors, inductors,
  independent sources and controlled sources, driven and loaded as `[ports]` says. With
  `op_amp_states = "excluded"`, the claim is: every netlist in `K` whose transfer function meets
  the listed assertions has at least `n` capacitors and inductors. Active parts are then
  stateless (ideal controlled sources). With `"included"`, the class also contains netlists with
  any lumped macromodels, and every capacitor and inductor counts, including those inside
  macromodels. The claim is relative to the convention, as #10797 requires: an op-amp
  macromodel carries state, so a design with `n - 1` filter capacitors and two-pole op-amps is
  not a counterexample to an `excluded` claim.
- **Certificate.** Two parts, neither available yet: the degree bound of #10482 milestone 5 (the
  order of every transfer function of a well-posed netlist is at most its number of reactive
  elements, less capacitor-only loops and inductor-only cutsets; the exact statement and its source
  are still to be located), and a minimum-order certificate for the assertions (#10482 milestone
  6: every real-rational `H` meeting them has degree at least `n`).
- **Relation to `[[required]]`.** When the design has exactly `n` counted reactive elements, the
  claim implies that opening or shorting any one of them breaks the listed assertions, for every
  topology and every choice of values.
- The claim does not say the design meets the assertions; if it should, claim them as well.

### `[[alternates]]`

Second sources: the listed assertions hold for each option of a part. Specified.

| Field | Type | Req. | Default | Meaning |
|---|---|---|---|---|
| `part` | element or instance name | yes | — | The part. |
| `options` | array of inline tables | yes | — | Each `{ subckt }`, `{ value }` or `{ line }`, as in `substitute`. |
| `asserts` | array of entry names | no | every claimed assertion | Hold for every option. |
| `rationale` | string | no | — | Printed (procurement, cost, size). |

The meaning is the conjunction, over the options, of the `holds` variant with that substitution.
The certificate is one check per option, or one box check when the options are described as a
parameter range. A substituted part is only as good as its model, and vendor models carry licence
terms (#9978) that must be checked before a model is committed. There is no trade-off kind:
trade-offs between parts are design rationale, shown mechanically by variants with different
`holds`/`fails` sets and explained by `rationale`.

### The certificate bundle

Certificates live in a separate bundle, so the spec stays readable and the generator can be rerun
without touching it (#10797 milestone 3). Specified so far:

- The bundle maps each entry name (assertion, variant, and generated names `required/<part>/<change>`,
  `alternates/<part>/<i>`, `minimal/<i>`) to a certificate of the kind's checker type, and each
  `<entry>/<u>` to a certificate of a used assertion `u` on that entry's edited netlist
  ([`uses`](#assert)).
- A missing certificate makes that entry undecided, with the reason "no certificate"; it is not
  an error.
- Certificates per subcircuit instance, the bundle's file format and the spec hash are not yet
  specified ([§8](#8-later-additions-not-yet-specified); #10797 milestones 3 and 5).

## 6. Assertion kinds

The kinds form a closed list. Each entry gives the fields beyond the common ones, the meaning as a
property of the netlist, the certificate and checker, and the possible results: **pass**, **fail**
with a witness, or **undecided** (no certificate, a certificate that does not check, or not enough
precision). Unless a kind says otherwise, it uses its ports' terminations, is quantified over its
parameter box, and claims that the response it reads is defined (the terminated netlist is
well-posed, and for frequency kinds has no pole on the band).

All kinds are **specified** in syntax and meaning by this reference, except the reserved ones:
`divider_range`, `average_ratio` and `spur_offsets` (their subjects are open, Q10), and the
reserved fields named in `stability`, `period` and `trace_count`. The reader rejects those. The
status lines name the checkers; [§1](#1-status-markers) says what a checker on a rational model
does and does not establish without a bridge.

### Frequency and immittance

#### `gain`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `from`, `to` | port names | yes | Input port (a source port, driven) and output port (measured); they may be the same port ([§5](#the-terminated-netlist-of-a-claim)). |
| `band` | `[lo, hi]` frequencies | yes | Closed band; `hi` may be `"inf"`. |
| `reference` | `"absolute"` or `"dc"` | no (`"absolute"`) | Divide by `\|H(0)\|` for `"dc"`. |
| `at_most`, `at_least` | magnitude (dimensionless, or `Ω`/`S` across mixed measures) | at least one bound | Bounds on `\|H\|`. |
| `at_most_db`, `at_least_db` | level | | The same in dB. At most one upper and one lower bound in all. |
| `ripple_db` | level | | `max \|H\| / min \|H\|` over the band is at most `10^(r/20)`. |

- **Meaning.** For every fixed parameter point, `H(s)`, the transfer function from the input
  port's source to the output port's measured signal, has no pole at `i ω` for `ω = 2 π f`,
  `f` in the band, and the bounds hold there.
- **Certificate.** Checker on `main`: `RatLTI.gainLe`, `RatLTI.gainGe`, `RatLTI.dbLeVerdict`,
  `RatLTI.dbGeVerdict` with `RatLTI.norm_le_of_gainLe` and `RatLTI.le_norm_of_gainGe`
  (`FrequencyCertificate.lean`, #8974, #8991), on the realization that `Text.checkText` ties to
  the netlist. Over one parameter interval: `ParamTF.gainLeBox` and `ParamTF.norm_le_of_gainLeBox`
  (`ParamGainCertificate.lean`, #10451). Over a box of component values: `boxCheck` in #10720
  (open). `ripple_db` combines an upper and a lower bound; no single checker.
- **Results.** Pass; fail with a parameter point and a rational frequency (`RatLTI.findWitness`,
  `ParamTF.violatesLe`); undecided, in particular at band ends tight against the limit.

#### `impedance`

An impedance mask at a port: `|Z| ≤ target` on bands (#9376).

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `port` | port name | yes | Where the impedance is seen. |
| `quantity` | `"impedance"` or `"admittance"` | no (`"impedance"`) | |
| `mask` | array of `{ band, at_most, at_least }` | yes | One row per band; every row must hold. At a frequency in two closed bands, both rows apply (#9678's pitfall at exactly 1 MHz). |

- **Meaning.** For every parameter point, the driving-point impedance (or admittance) at the
  port, with nothing attached there and every other port at its passive termination
  ([§5](#the-terminated-netlist-of-a-claim)), has no pole on each band, and its magnitude lies
  within the row's bounds there.
- **Certificate.** Checker on `main`: `Immittance.checkOn`, `Immittance.drivingPointImpedance_holds`,
  `ImmittanceBounds.Holds.inv` (`PortImmittance.lean`, #10141). For a parallel bank, the
  branch-sum route `SeriesBank.bandCheck` (`SeriesBankBounds.lean`, #10565). Over a declared box:
  #10990 (open). Static path resistance is not this kind (#9678's pitfall): it is not yet
  specified.
- **Results.** Pass; fail with a point and a frequency (`Immittance.findWitness`,
  `ImmittanceBounds.not_holds_of_violated`); undecided.

#### `passivity`

Passivity of a netlist or of data (#10721, #11039).

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `ports` | array of port names | one of `ports`, `data` | The netlist seen at these ports ([immittance kinds](#the-terminated-netlist-of-a-claim)). |
| `data` | path of a Touchstone file | one of `ports`, `data` | Scattering data at listed points; the file's own reference impedance. |
| `form` | `"impedance"` or `"scattering"` | no (`"impedance"` for netlists) | Netlists: the `Z` matrix, or `S` with the ports' common `z0` ([§5](#reference-impedances-and-scattering-parameters)). Data are always `"scattering"`. |
| `sense` | `"frequency"` or `"energy"` | no (`"frequency"`) | Netlists only: an inequality on the imaginary axis, or energy passivity in time. |
| `band` | `[lo, hi]` | no (all frequencies) | `sense = "frequency"` and data only: restrict to a band; for data, only listed points in the band. Rejected with `sense = "energy"`. |
| `gain_at_most` | dimensionless, `≥ 0` | no (`"1"`) | Scattering form and data only: the bound `g` below. `"1"` is passivity. Negative values are rejected ([§3](#empty-and-reversed-domains)). |
| `precision` | `{ terms, grid }` | no | Data in `MA`/`DB` format: series terms and rounding grid of the enclosures. |

- **Meaning, netlist, `sense = "frequency"`.** For every parameter point and every `ω = 2 π f`
  with `f` in the band: `i ω` is not a pole, and, in the impedance form,
  `Z(i ω) + Z(i ω)ᴴ ⪰ 0`; in the scattering form, `g² I - S(i ω)ᴴ S(i ω) ⪰ 0`, that is
  `‖S(i ω) v‖ ≤ g ‖v‖` for every `v`. This is an inequality on the imaginary axis only; it does
  not say that the netlist is stable or that it cannot deliver energy in a transient.
- **Meaning, netlist, `sense = "energy"`** (impedance form only). For every parameter point and
  every input continuous on `[0, T]`, the solution from the zero state satisfies
  `∫₀ᵀ ⟨I, V⟩ dt ≥ 0`: the ports absorb energy (`LTISystem.IsPassive`, `PositiveReal.lean`). The
  two senses are different properties, and a spec claims the one it needs.
- **Meaning, data.** At each listed frequency in the band, `g² I - Sᴴ S ⪰ 0` for the exact value
  of each entry. A band with no listed frequency is rejected by `certify`, not passed
  ([§3](#empty-and-reversed-domains)).
- **Certificate.** Netlist, checker on `main`, on a rational realization of the port relation:
  `PositiveRealCert.check` with `PositiveRealCert.isPassive` (`sense = "energy"`) and
  `PositiveRealCert.posSemidef_transferFunction_add_conjTranspose` (all `ω`, with a Hurwitz
  `A`) or `posSemidef_transferFunction_add_conjTranspose_of_isUnit` (each `ω` that is not a
  pole), refuted by `GainWitness` (`PositiveRealCertificate.lean`); for the scattering form,
  `BoundedRealCert.check` with `γ² = g²` and `BoundedRealCert.sq_norm_transferFunction_mulVec_le`
  (`BoundedRealCertificate.lean`). These certify the whole axis; a band-restricted check has
  no checker yet. The bridge from the netlist's port relation to the realization is not yet
  written ([§1](#1-status-markers)). Data in `RI` format: checker in #10721 (open):
  `passivityVerdict`, `gainLeVerdict` (`LDLᴴ` over `ℚ(i)`). Data in `MA`/`DB` format: checker
  in #11039 (open): `gainLeMargin` on certified disks (`maDisk_contains`, `dbDisk_contains`).
- **Results.** Pass; fail with a frequency and a vector `v`; undecided. A check on enclosures
  (`MA`/`DB` data) passes only with a positive margin, so at a point where the inequality holds
  with equality it cannot pass; a coarse `precision` can leave a narrow failure undecided
  (#11039's tests). Whether an exact check can pass at equality depends on the checker
  ([§7](#three-valued-results)).
  Passivity at listed points says nothing between them.

#### `reciprocity`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `ports` / `data` | as for `passivity` | one | |
| `form` | `"impedance"` or `"scattering"` | no (`"impedance"` for netlists) | The matrix compared with its transpose. Data are always `"scattering"`. |
| `band` | `[lo, hi]` | no (all frequencies) | As for `passivity`. |
| `within` | `Ω` (impedance form) or dimensionless (scattering form, data) | no (`"0 Ω"` or `"0"`) | `ε` below; a value in the other form's unit is rejected. |
| `precision` | as for `passivity` | no | |

- **Meaning.** Netlist, impedance form: for every parameter point and every `ω` in the band that
  is not a pole, `|Z_ij(i ω) - Z_ji(i ω)| ≤ ε` for every pair `i ≠ j`. Netlist, scattering form:
  the same for `S` with the ports' common `z0`. Data: at each listed point in the band,
  `|S_ij - S_ji| ≤ ε` for every pair; a band with no listed point, or a one-port file, is
  rejected by `certify` ([§3](#empty-and-reversed-domains)). With `ε = 0` the two netlist
  forms agree wherever both are defined (with one real `z0`, `Z = Zᵀ` exactly when `S = Sᵀ`);
  with `ε > 0` they are different claims, which is why `ε` carries the form's unit.
- **Certificate.** Data: checker in #10721 (open): `nonReciprocalPairs`; with margins, #11039
  (open): `reciprocityPair`, `reciprocityReport`. Netlist: no checker yet.
- **Results.** Pass; fail with a pair and a point; undecided. With `MA`/`DB` data, a pass at
  `ε = 0` is impossible (the enclosures have positive radius), but a fail is not: an enclosure
  of `S_ij - S_ji` that excludes the disk of radius `ε` proves the pair non-reciprocal, at
  `ε = 0` as at any other tolerance.

#### `phase_margin`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `loop` | element name | yes | A `G` or `E` element; the loop is its return ratio. |
| `at_least` | phase, `0 deg ≤ φ < 180 deg` | yes | Margin at every gain crossover. Other values are rejected. |
| `crossover_band` | `[lo, hi]` | no | Also claim that every crossover lies in the band. |

- **Meaning.** Let `T` be Bode's return ratio of the element (`Netlist.returnRatio`: the element
  becomes a test source, the other independent sources are zeroed, and `T` is the gain times the
  transfer function to minus its control voltage). For every parameter point and every `ω > 0`
  with `|T(i ω)| = 1`: `arg (-T(i ω)) ≥ φ`. A phase margin is not a stability proof; a spec that
  needs stability claims `stability` as well.
- **Certificate.** Checker on `main`: `RatLTI.phaseMarginGe` with `RatLTI.phaseMargin_of_phaseMarginGe`
  (`MarginCertificate.lean`, #9997), applied to `LoopCert.loopLTI`, whose transfer function is the
  return ratio by `LoopCert.transferFunction_loopLTI` (`ReturnRatio.lean`, #10203); refuted by
  `RatLTI.phaseMarginRefuted`. A loop gain uncertain by a real factor in an interval is handled by
  the checker's gain interval. The checker also proves that every crossover lies in its band
  `[ω₁, ω₂]`.
- **Results.** Pass; fail with a band containing a crossover where the margin is smaller;
  undecided. **Supported range.** The checker's sector is `arctan t ≤ arg (-L) ≤ 180°` for a
  rational `t ≥ 0` (`arctan_le_arg_iff`), so it certifies margins `0 deg ≤ φ < 90 deg` only, with
  a rational `t ≥ tan φ` chosen by the certificate. A claim with `90 deg ≤ φ < 180 deg` is
  specified but has no checker yet, and is undecided.

#### `gain_margin`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `loop` | element name | yes | As for `phase_margin`. |
| `at_least` | positive dimensionless, or level | yes | `"4"` or `"12.04 dB"`; `"inf"` for no phase crossover. `"0"` and negative values are rejected. |

- **Meaning.** For the positive rational (or, from dB, positive real) `g`: for every parameter
  point and every `ω > 0` where `T(i ω)` is a negative real number, `|T(i ω)| ≤ 1 / g`. With
  `"inf"`: there is no such `ω`. The checker also requires `0 < g` (`gainMargin_of_gainMarginGe`).
- **Certificate.** Checker on `main`: `RatLTI.gainMarginGe` with `gainMargin_of_gainMarginGe`,
  `RatLTI.noPhaseCrossover` with `not_phaseCrossover_of_noPhaseCrossover`, refuted by
  `RatLTI.gainMarginRefuted` (`GainMarginCertificate.lean`, #10203), with the `LoopCert`
  corollaries.
- **Results.** Pass; fail with a band containing a phase crossover; undecided.

### Stability

#### `stability`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `domain` | `"continuous"`; `"sampled"` reserved | no (`"continuous"`) | `"sampled"` is reserved and rejected until its subject is specified (Q10). |
| `decay_rate_at_least` | `1/s` (written `"15000 Hz"`; see Q9) | no | Exponential decay at least this fast. |
| `spectral_radius_at_most` | dimensionless | — | Reserved (sampled only); rejected. |
| `model` | — | — | Reserved (sampled only; which sampled model of the netlist, #9896); rejected. |

- **Meaning.** Continuous: for every parameter point (or every path, for `time_varying`
  parameters), the terminated netlist with zero input is well-posed and every trajectory
  satisfies `‖x(t)‖ ≤ M e^{-α t} ‖x(0)‖`; for `time_varying` parameters, every solution that
  exists ([`[parameters]`](#parameters)). Sampled (reserved): the sampled model is Schur stable,
  with spectral radius at most `ρ`; it is accepted once Q10 fixes how the sampled model is
  named.
- **Certificate.** Continuous, checker on `main`: `NetlistCert.check` and `Text.checkText` with
  `NetlistCert.Guarantee` (`NetlistCertificate.lean`), built on `LyapunovCert.check` and
  `DecayCert`; over a box `PolytopeLyapunovCert.checkBox` (fixed:
  `isExponentiallyStable_of_checkBox`; time-varying: `exists_norm_le_exp_of_checkBox`). Refuted
  by `InstabilityCert` (`LDLCertificate.lean`; `NetlistInstability.lean`). `Text.checkText` is
  the one netlist-level bridge on `main`: it ties the certificate to the parsed netlist text, which
  today must contain its terminations as lines ([§5](#the-terminated-netlist-of-a-claim)). The box
  theorems are about a matrix family `A(θ)`, with no bridge from a netlist box yet. Sampled
  (reserved): checker in #10575 (open): `SchurCert`, `PolytopeSchurCert.checkBox`,
  `SchurInstabilityCert`.
- **Results.** Pass; fail with an instability witness (an unstable mode and its growth rate) at
  a parameter point; undecided.

### Time domain

#### `step`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `from`, `to` | port names | yes | |
| `stimulus` | `{ class = "step", … }` | yes | |
| `window` | `[t₀, t₁]` | no (`["0 s", "inf"]`) | Where the band fields apply. |
| `at_most`, `at_least` | the output's unit, per unit step | no | Bounds on `y(t)` in the window. |
| `overshoot_at_most` | dimensionless | no | [§4](#conventions-fixed-by-the-language). |
| `settle` | `{ within, by }` | no | `within`: absolute or relative; `by`: a time. |

- **Meaning.** For every step in the stimulus class and every parameter point, the response at
  the output from the initial state satisfies each bound. Linear circuits are read per unit step
  and scaled; for nonlinear circuits the bound must hold for every amplitude in the class.
- **Certificate.** Checker on `main`: `StepBandCert.check`, `StepBandCert.encloses`, read through
  `StepBand.maxLe` and `StepBand.settles` (`StepBandCertificate.lean`, #9372); integer arithmetic
  on `main` (#10736). Over a box, a common decay envelope from `PolytopeLyapunovCert` gives a weaker
  settling time (#9894's `box_R5`); step bands over a parameter interval: no checker yet.
- **Results.** Pass; fail with an instant and a parameter point where exact evaluation breaks the
  bound (an enclosure at a row's time, `StepBand.Encloses.mem_rows`); undecided.

#### `peak`

The worst case over all inputs in an envelope.

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `from`, `to` | port names | yes | |
| `stimulus` | `{ class = "envelope", at_most = U }` | yes | |
| `at_most` | the output's unit | yes | `\|y(t)\| ≤ Y` for every `t ≥ 0`. |

- **Meaning.** For every input continuous on `[0, ∞)` with `|u(t)| ≤ U` and the initial state
  `rest`, the output deviation satisfies `|y(t)| ≤ Y` for all `t`.
- **Certificate.** Checker in #10824 (open): `L1Cert.check`, `L1Cert.sound`, with the gain theorem
  `LTISystem.abs_zeroStateOutput_apply_le` (`PeakGain.lean`): `Y ≥ (|D| + ‖h‖₁) U`.
- **Results.** Pass; fail with a near-worst input (the sign pattern of the lower bound; that
  bounded inputs attain the gain is not yet proved, so a fail result is not available yet);
  undecided.

### DC operating point

#### `dc_operating_point`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `expect` | `"exists"`, `"unique"` or `"none"` | yes | |
| `probes` | array of `{ port }` or `{ node }` | no | For `"unique"`: these readings are determined. |

- **Meaning.** `exists`: the terminated netlist with its DC sources has an operating point
  (`Netlist.IsOperatingPoint`). `unique`: it has one, and every operating point gives the same
  probe readings. `none`: it has no operating point (a contradiction, such as two different
  ideal sources in parallel).
- **Certificate.** Checker on `main`: `checkDCContradiction` (for `none`), `checkDCAmbiguity` (a
  witness against `unique`) (`DCCertificate.lean`, #9648); `portForm?`, `classifyOnePort` and
  `dcPortBehavior_iff_of_checkPortCert` (`Port.lean`, #10456); an accepted `NetlistCert` fixes the
  operating point `z₀`. Nonlinear netlists: diodes and level-1 MOSFETs on `main` (#10831).
- **Results.** Pass; fail with a contradiction or an ambiguity certificate; undecided.

### Load isolation and operating range

#### `attenuation`

Isolation of an observation port from a load (#10746).

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `from` | port name | yes | The disturbance input (for example a load current). |
| `to` | port name | yes | The observed port. |
| `stimulus` | `{ class = "envelope", at_most = I }` | yes | Here `I` bounds the difference of the two inputs below, not each input. |
| `at_most` | the output's unit | yes | |

- **Meaning.** For every parameter point and any two inputs at `from`, continuous on `[0, ∞)`
  and differing by at most `I` at every `t ≥ 0`, applied to the terminated netlist from the same
  state (the operating point for `initial = "rest"`, any common state for `initial = "any"`),
  the outputs at `to` differ by at most the bound at every `t ≥ 0`. The
  terminated netlist has `from` as its only input, so the two runs agree everywhere else.
- **Certificate.** Checker in #10866 (open):
  `LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`, with `ε` from #10824's `L1Cert`.
  Nonlinear regulators through #10762: no checker yet.
- **Results.** Pass; undecided.

#### `operating_region`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `devices` | array of patterns | yes | |
| `region` | `"forward"`, `"saturation"`, `"linear"`, `"cutoff"` | yes | Per device type. |
| `stimulus` | `{ class = "envelope", … }` | no | |

- **Meaning.** For every input in the class and every parameter point, every listed device
  stays in the region along the trajectory. This is the premise of #10762's bridge from a linear
  certificate to the nonlinear circuit.
- **Certificate.** No checker yet (#10762). Device laws and DC operating points: #10831 (on `main`).

### Digital structure

These kinds read the digital netlist of `[design]` with `format = "digital"` (#10808, open:
`Netlist.step`, `isLinearMap_step`, `isAffine_step`, `Netlist.stateMatrix`, `step_eq_mulVec`).

#### `lfsr`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `registers` | array of patterns | yes | The state bits, in order. |
| `polynomial` | string, for example `"x^7 + x^6 + 1"` | yes | Feedback polynomial over GF(2). |
| `form` | `"fibonacci"` or `"galois"` | no (`"fibonacci"`) | |
| `primitive` | boolean | no (`false`) | Also claim `p` primitive, so every nonzero state has period `2^n - 1`. |

- **Meaning.** The next-state map restricted to the registers is linear over GF(2) and its
  matrix is the companion matrix of `p` (or its transpose).
- **Certificate.** Checker in #10841 (open): the companion check by `decide`,
  `Netlist.minimalPeriod_step_of_primitive`, `OrderCert.check` with `OrderCert.irreducible_and_orderOf_root`,
  `rabinCheck` with `irreducible_and_orderOf_root_of_rabinCheck`; similarity certificates
  between forms (`minimalPeriod_mulVec_of_similar`).
- **Results.** Pass; fail (the matrix differs, or `rabinCheck` is false and `p` has a proper
  factor); undecided.

#### `period`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `registers` | array of patterns | yes | The state whose period is claimed. |
| `modulator` | — | — | Reserved and rejected: how a modulator model that is not a netlist is named (Q10). |
| `equals`, `divides`, `multiple_of` | integer or string `"2^k"`, `"2^k - 1"` | one | The minimal period, from every allowed starting state. |
| `from_states` | `"nonzero"`, `"any"` or `"seed"` | no (`"nonzero"`) | Which starting states. |

- **Meaning.** From every allowed starting state and with constant inputs, the minimal period of
  the state sequence satisfies the claim.
- **Certificate.** LFSRs: checker in #10841 (open), as for `lfsr`. MASH modulators: #10568 (on
  `main`) and #10576 (open) prove accumulator return periods for odd first-stage seeds
  (`MASH.map_acc_runState_eq_iff_of_odd` and the order-specific theorems). That the **output**
  sequence has the same minimal period is open (#10810 question 1), so a period claim about a
  modulator's output has no checker yet.
- **Results.** Pass; fail with a state and a shorter return; undecided.

#### `linear_complexity`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `signal` | net name | yes | The output bit sequence. |
| `at_least` / `equals` | integer | one | Linear complexity over GF(2). |
| `window` | integer number of cycles | no | For a prefix: the linear-complexity profile at that length. |

- **Meaning.** The sequence of values of the net, from every allowed starting state, has the
  stated linear complexity (of the whole sequence, or of its first `window` terms).
- **Certificate.** Checker in #10914, #10952 and #11040 (open): `prefixLinearComplexity`,
  `berlekampMassey`, `berlekampMassey_correct`, `prefixLinearComplexity_eq_berlekampMassey`.
- **Results.** Pass; fail (a shorter generator, from Berlekamp–Massey); undecided.

#### `coprime_periods`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `of` | array of two entry names | yes | Two `period` assertions. |

- **Meaning.** The two periods are coprime, so the joint state has their product as its period.
- **Certificate.** Checker in #10841 (open): `minimalPeriod_prodMap_of_coprime`,
  `coprime_two_pow_sub_one_two_pow`.

### Modulators and frequency plans

These kinds are about a delta-sigma modulator or a synthesizer's frequency plan, which are not
netlists today. Their subjects are not yet specified (Q10), so **all three kinds are reserved**:
the reader rejects them, as it rejects `stability` with `domain = "sampled"` and `period` with
`modulator`. One rule covers all of these: a kind or field whose required subject has no syntax
yet is rejected, not accepted and left undecided. The fields below record what the checkers
need, for the draft that specifies the subjects.

#### `divider_range` and `average_ratio`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `modulator` | — | yes | Not yet specified (Q10). |
| `within` | `[lo, hi]` integers | `divider_range` | The output (and so the instantaneous divide ratio `N + y`) stays in the range. |
| `equals` | ratio | `average_ratio` | The average of the output over a period is exactly `F / M`. |

- **Certificate.** Checker on `main` (#10568, `DeltaSigma.lean`): `MASH.output_mem_Icc`,
  `MASH.sum_output_sub`, `MASH.abs_sum_output_sub_le`, `MASH.noise_transfer`.

#### `spur_offsets`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `plan` | — | yes | Not yet specified (Q10): references, divider bands, threshold and rule. |
| `band` | `[lo, hi]` | yes | Requested output frequencies. |
| `outside` | array of `[lo, hi]` offset bands | yes | Forbidden spur offsets. |

- **Meaning.** For every request in the band and every admissible run of the plan (every
  rounding within the stated errors), the integer-boundary spur offset is zero or outside the
  forbidden bands (#10364's `SpurFree`).
- **Certificate.** Checker in #10364 (open): `FracNPlan.checkCells`, `spurFree_of_checkCells`,
  `spurForced_of_checkCells`.
- **Results.** Pass; fail on a cell of requests where every admissible run has a forbidden spur
  (`SpurForced`); undecided cells, reported with their total width.

### Statistical

#### `trace_count`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `attack` | `"any_test"`; `"single_sample"` reserved | yes | The class of distinguishers. `"single_sample"` is reserved and rejected (Q13). |
| `at_least` | integer | yes | `n`: the number of observed samples, in all traces together, that any test needs. |
| `advantage` | dimensionless, in `(0, 1)` | yes | `δ`. `1` is rejected (below). |
| `from` | port name | yes | The one input through which the secret acts: a source port. |
| `swing_at_most` | the input's unit, positive | yes | `I`: how far the inputs of two secrets may differ at `from`. |
| `observe` | port name | yes | Where the samples are taken; read as `measure` says. |
| `factor_at_least` | — | — | Reserved and rejected (Q13): a factor relative to the design without the countermeasure. |

- **Meaning** (specified for `attack = "any_test"` with `noise.model = "gaussian_floor"`; the
  other noise models are accepted by `[assumptions]` but this kind has no meaning under them yet).
  The experiment: fix any two secret values `s₀`, `s₁`. An observer records `N` traces of `d`
  samples each, at times `τ(r, k) ≥ 0` fixed in advance. Trace `r` under the secret `s` is a run
  of the terminated netlist with input `from` and output `observe`
  ([§5](#the-terminated-netlist-of-a-claim)), from an initial state that depends on neither the
  secret nor the run's input, driven at `from` by a signal `u_{s,r}` continuous on `[0, ∞)`.
  The secret acts only through that signal, and only within the swing: for every `r` and every
  `t ≥ 0`, `|u_{s₀,r}(t) - u_{s₁,r}(t)| ≤ I`. Every other port carries its passive termination
  and the netlist's own sources keep their DC values, so the two runs of a trace agree off
  `from`. Each sample is the noiseless signal at `observe` at that time plus Gaussian noise of
  one variance `v ≥ sd²`, independent across samples and traces and of the secret (the
  `gaussian_floor` assumption, with `sd > 0`). A **test** is any measurable set `A` of
  observation vectors, and its **advantage** is `|P_{s₀}(A) - P_{s₁}(A)|`. The claim: for all
  such inputs, every test with advantage at least `δ` has `N d ≥ n`. There is no baseline
  design in this form; the count is absolute.
- **Restrictions** (specified). The reader rejects: `advantage` outside `(0, 1)`; `sd ≤ 0`, or
  no `noise` entry of model `gaussian_floor` whose `port` is `observe` or unset; a `from` that is
  not a source port; `from = observe`; `swing_at_most ≤ 0`; a `parameters` box with a
  `time_varying` coordinate. The advantage `1` is excluded because it makes the claim vacuous:
  the laws of the record under the two secrets are finite products of Gaussians of positive
  variance, which have the same null sets, so no test has advantage `1` and every `n` would
  pass. A claim that perfect discrimination is impossible is not a trace count and is not
  specified.
- **Certificate** (provisional: the premises below have no netlist binding yet). The
  certificate names one `attenuation` assertion `a` in `uses` that matches this claim: the same
  `from` and `to = observe`, the same terminations (`port_overrides`), a stimulus with
  `initial = "any"` and bound `at_most ≥ swing_at_most`, and a box containing this claim's
  box, all read in the same netlist ([`uses`](#assert)). Write `b` for `a`'s `at_most`. The check is the rational inequality
  `n b² ≤ 4 δ² sd²`; with `b = 0` it holds for every `n`.
  - *Why it suffices.* `a`'s meaning, applied to the two runs of each trace, bounds every
    sample difference by `b`: the experiment's runs start from the same state, agree off
    `from`, and their inputs are continuous and differ there by at most `I ≤` `a`'s bound. Then
    `Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub_of_abs_sub_le`
    (#10866, open; hypotheses `0 < σ² ≤ v` with `σ² = sd²`, sample differences at most `c = b`,
    `A` measurable, `0 ≤ δ`) gives `4 δ² sd² ≤ N d b²` for every test of advantage at least `δ`.
    With `b > 0` this is `N d ≥ 4 δ² sd² / b² ≥ n`; with `b = 0` it contradicts `δ > 0`, so no
    test reaches advantage `δ`.
  - *The LTI route to `a`.* For a linear netlist, `a` itself is certified by
    `LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single` (#10866), whose further premises
    are that every kernel entry `h τ i j'` of the observed output is integrable on `(0, ∞)` and
    that `|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`, with `b = ε I`; `L1Cert.sound` (#10824, open) gives
    the integrability and the integral bound of the entry it checks, so every input entry needs
    one. `Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_output_sub`
    (#10866) is the composed statement.
  - *What is not bound yet.* No bridge from the netlist to the theorem's `LTISystem` and its
    solutions, and none from the spec's noise entry to the record's law
    `Measure.pi (Measure.pi (gaussianReal …))`; until both exist the claim is provisional. No
    checker for the digital leakage model of #11009 (its `leakage` assumption).
- **Reserved forms.** The `p²` factor of random shifts in #10862 (open:
  `mul_sq_integral_gaussianMixture_eval_sub_le`, and `klDiv_gaussianMixture_le` against every
  test) compares signal-to-noise ratios of fixed linear statistics; it is not a bound on trace
  counts, and the translation into a count is a small-correlation approximation (#11009
  milestone 5). So `factor_at_least` and `attack = "single_sample"` are reserved until Q13 fixes
  the adversary, the comparison experiment and its baseline design, and the hypotheses
  (independence across traces, the noise model, the variance factor).
- **Results.** Pass; undecided. There is no fail result: a trace count is a lower bound, and a
  failure would need an explicit test.

### Hiding kinds

These state the properties of a random-delay countermeasure (#11009). They read a digital
netlist.

#### `equivalence`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `gated` | pattern | yes | The datapath whose registers advance only when enabled. |
| `enable` | net name | yes | The clock-enable net. |
| `against` | `{ netlist }` | yes | The reference datapath, without enables. |

- **Meaning.** For every enable sequence and every input sequence, the gated datapath's values
  on its enabled cycles are exactly the reference's trace: dummy cycles change only the timing.
- **Certificate.** No checker yet: a structural check of the enable wiring plus the gating
  theorem (#11009 milestone 1).

#### `noninterference`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `from` | array of patterns | yes | Secret inputs. |
| `to` | array of patterns | yes | Nets that must not depend on them. |

- **Meaning.** No path in the netlist graph leads from any `from` net to any `to` net (through
  gates and flip-flops). With the seed assumption, the law of the `to` nets does not depend on
  the secret.
- **Certificate.** No checker yet: reachability decided by the kernel (#11009 milestone 2).
- **Results.** Pass; fail with a path; there is no undecided case once a checker exists.

#### `delay_law`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `signal` | pattern | yes | The delay bits. |
| `slots` | integer `p` | yes | Delays take values `0, …, p - 1`. |
| `law` | `"uniform"` or an array of `p` ratios | no | The exact law of one delay. |
| `peak` | ratio | no | The maximum probability `p̂` of one delay. |
| `cumulative_over` | integer number of delays | no | Also claim the law (or `p̂`) of the sum of this many consecutive delays. |

- **Meaning.** Under the `seed` assumption, each delay has the stated law (or maximum
  probability), and the sum over `cumulative_over` delays has the law implied by independence.
- **Certificate.** No checker yet: exhaustive enumeration over seeds for small generators, or
  the GF(2) rank argument of `joint_uniform` (#11009 milestone 2).

#### `joint_uniform`

| Field | Type | Req. | Meaning |
|---|---|---|---|
| `signal` | pattern | yes | The bits. |
| `window` | integer number of cycles | yes | |
| `inputs` | array of patterns | no (`[design].seed`) | The random inputs, with any `entropy` inputs. |

- **Meaning.** Under the assumptions on the random inputs, the listed bits over the window are
  jointly uniform.
- **Certificate.** A GF(2) matrix `M` from random bits to the listed bits (extraction in #10808,
  open: `step_eq_mulVec`, `Netlist.inputMatrix`, `Netlist.stateMatrix`) and a right inverse `R`
  with `M R = I`. No checker for the right inverse yet.
- **Results.** Pass; fail with a nonzero `v` with `vᵀ M = 0` (a linear relation among the bits,
  for example from Berlekamp–Massey, #11040, open); undecided.

## 7. Results and the report

### Three-valued results

Every claim gets one of three results (#9678, #11039). PASS and FAIL are statements of the same
strength as `certify_sound`: both are conditional on `spec.assumptions.Hold N` (which includes
`[models]` and, for edited netlists, the assumptions read in `N'`, [§2](#the-statement)) and on
the model of `N` that `Satisfies` uses, and both are about the claim's own quantifiers
([§5](#variant)).

- **Pass.** The certificate checks, and so `Hold N →` the claim. For bounds, the report gives the
  certified margin to the limit.
- **Fail.** A checked witness gives `Hold N →` the negation of the claim: a parameter point with
  a frequency, time, vector or path, or a structural witness (a DC contradiction, an unstable
  mode). The report gives the witness and, where there is a number, how far past the limit it
  lies. A failed claim gives this theorem whatever the other claims say (#9678).
- **Undecided.** With a reason:
  - no certificate in the bundle;
  - the certificate did not check, with where it failed (for example, a negative pivot at index
    `i`);
  - the certificate checked but is not tight enough, or the precision is too coarse;
  - the kind has no checker yet, or no bridge from the netlist to its checker
    ([§1](#1-status-markers)); such a claim is reported as undecided with that reason.

**Undecided is not fail.** `certify` returns `true` only when every claim passes.

**Equality.** Whether a claim that holds with equality can pass depends on the checker, not on a
blanket rule. An exact check can pass at equality: `dbLe x L` decides `0 ≤ x ≤ 10^(L/10)` for a
squared gain `x`, and `dbLe 1 0` is `true`, so a gain of exactly `1` passes
`at_most_db = "0 dB"`. A check on enclosures (`MA`/`DB` data, the rational enclosure of `π` at a
band end in hertz) needs slack, so a claim tight at such a point stays undecided. The converse
also holds for enclosures: a strict violation can be proved by an enclosure that excludes the
limit, even at tolerance zero (non-reciprocity of `MA`/`DB` data, [`reciprocity`](#reciprocity)).

### What `certify` prints (planned)

The format below is a sketch, not specified. One line per claim, then the assumptions. The
sample shows the TIDA example of [§9](#9-worked-examples) as it would print once the J3
conversion there is a checked witness; today `stopband` is undecided.

```text
certify  spec tida060021.toml  netlist tida060021_board.cir  bundle tida060021.certs
claims   7 pass, 1 fail, 2 undecided           certify = false

PASS       stable              exponentially stable; box: nominal
PASS       stopband-nominal    |H| ≤ 500/999 on [4.53 MHz, inf); margin …
FAIL       stopband            |H| ≤ 500/999 on [4.53 MHz, inf) over the BOM box
                               witness: fast corner of the box, f = …, |H| > 500/999
UNDECIDED  passband            no certificate
...
assumptions (not certified): none
noise model: none (no trace_count claim); otherwise the model and the theorem used
models (trusted as stated): OPA2810 macromodel of the netlist, every band
rationale:
  no-R9      R9 and the load form the output divider; ...
```

## 8. Later additions (not yet specified)

These are sketched so that the first draft leaves room for them. The reader rejects every field
named here until a later draft specifies it.

- **`[data]`.** Named data files: Touchstone (#10721's reader), IBIS (#11018), impedance tables
  (#11019) and digitized curves (#9376 milestone 5). Each entry gives the file, its format and
  non-certified provenance and licence metadata (#9978), and assertions refer to it by name
  instead of by path.
- **Model error.** Beyond `valid_up_to`: parameter intervals, or a frequency-weighted
  multiplicative bound for fitted macromodels (TIPD118 milestone 6), so that a claim can be robust
  to the model's known error.
- **Instances, `same_as` and symmetry.**
  - `at = "X1"` on an assertion: the claim is about one subcircuit instance, certified once per
    definition and assembled through #9019 and #10745 (#10797 milestone 5).
  - `same_as = "X1"`: instance `X2` is isomorphic to `X1`, and `X1`'s certificates transfer through
    the isomorphism (`NetlistIso.guarantee`, `NetlistIso.isTrajectoryOn_iff`, #11006, on `main`).
  - A declared mirror symmetry, certified on the differential half circuit (#11041, open:
    `Mirror.check`, `Mirror.diffHalf`, `Mirror.halfCheck`), with `initial = "symmetric"`.
- **Trust boundary details.** The full list of what is trusted: the readers by name and version,
  a pinned exporter version for KiCad netlists, the assumptions; and the human-readable guarantee
  `certify` prints: what holds, under which assumptions, what is undecided.
- **Operating point, averaging and acquisition.** The operating point that linearized claims
  refer to (#10762, #9898), and averaged-model validity and acquisition (lock) as named entries of
  `[assumptions]` (#9896, #9897).
- **Spec hash.** A hash of the spec's printed form, stored in the certificate bundle, so that
  certificates cannot silently go stale when the spec changes.

## 9. Worked examples

Both examples are complete TOML that the planned reader would accept. Their netlist files are
described, not included. The status column says what certifies each claim today.

### TIDA-060021: a fourth-order low-pass filter

TI's TIDA-060021 board (#9374): two inverting multiple-feedback stages on an OPA2810, cutoff
1.04 MHz, pass-band ripple below 1 dB and 40 dB stop-band attenuation from 4.53 MHz (TIDUEH7B
Table 1, p. 2, as checked in #10362). The netlist `tida060021_board.cir` is #10362's `boardText`
without the generator, the load and the probe: node `vin` is J4 and node `out` is J3 (after
`R9 = 49.9 Ω`). The BOM box is #10365's: resistors within 1 %, the C0G capacitors within 5 %
(BOM TIDRZ56).

```toml
# TIDA-060021 fourth-order board (TIDUEH7B; netlist from schematic TIDRZ55, BOM TIDRZ56).

[design]
netlist = "tida060021_board.cir"
title   = "TIDA-060021 fourth-order 1 MHz low-pass"

[ports]
in  = { pos = "vin", drive = "voltage", source_impedance = "50 Ω" }   # 50 Ω generator at J4
out = { pos = "out", load = "50 Ω" }                                  # 50 Ω load at J3

[parameters]
R = { each = ["R1", "R2", "R3", "R5", "R6", "R8", "R9"], tolerance = "1%" }
C = { each = ["C8", "C9", "C12", "C13"], tolerance = "5%" }

[[assert]]
name       = "stable"
kind       = "stability"
parameters = "nominal"

[[assert]]
name       = "passband"
kind       = "gain"
from       = "in"
to         = "out"
band       = ["0 Hz", "1.04 MHz"]
reference  = "dc"
at_most_db = "1 dB"
source     = "TIDUEH7B Table 1, p. 2: pass-band ripple < 1 dB; this file reads it as no peaking"

[[assert]]
name     = "stopband"
kind     = "gain"
from     = "in"
to       = "out"
band     = ["4.53 MHz", "inf"]
at_most  = "500/999"          # unity at the op-amp output, through the nominal R9 divider
source   = "TIDUEH7B Table 1, p. 2: 40 dB from 4.53 MHz, read against the nominal gain 100"

[[assert]]
name       = "stopband-nominal"
kind       = "gain"
from       = "in"
to         = "out"
band       = ["4.53 MHz", "inf"]
at_most    = "500/999"
parameters = "nominal"

# Readings for the minimality claim only: not claimed of this board, which fails both.
[[assert]]
name        = "flat"
kind        = "gain"
from        = "in"
to          = "out"
band        = ["0 Hz", "1.04 MHz"]
reference   = "dc"
at_most_db  = "1 dB"
at_least_db = "-1 dB"
claimed     = false

[[assert]]
name       = "attenuation"
kind       = "gain"
from       = "in"
to         = "out"
band       = ["4.53 MHz", "inf"]
reference  = "dc"
at_most_db = "-40 dB"
claimed    = false

[[variant]]
name       = "no-R9"
short      = ["R9"]
expect     = "fails"
asserts    = ["stopband-nominal"]
parameters = "nominal"
rationale  = "R9 and the 50 Ω load divide the output by 500/999; without R9 the stop band is above the line"

[[required]]
part       = ["C8", "C9", "C12", "C13"]
breaks     = ["stopband-nominal"]
parameters = "nominal"
rationale  = "each filter capacitor is needed for the stop band"

[[minimal]]
reactive_elements = 3
asserts           = ["flat", "attenuation"]
op_amp_states     = "excluded"
rationale         = "#10482: the specification needs order 3; the board's order-4 choice is for phase linearity"
```

| Claim | Means | Status today |
|---|---|---|
| `stable` | With the generator zeroed (its `50 Ω` across `in`) and the `50 Ω` load at `out`, the nominal board is exponentially stable. | Pass on `boardText`: `Text.checkText` (`NetlistCert.Guarantee`, `board_guarantee`). |
| `passband` | For every BOM point, `\|H(f)\| ≤ 10^(1/20) \|H(0)\|` on `[0, 1.04 MHz]`. This is a chosen reading of "ripple < 1 dB" (no peaking); `flat` is the other. | Nominal only: `board_passband_le` (#10362). Over the box: undecided, no certificate; the intended checker is a whole-box gain check (#10720, open, covers bands `[f₀, ∞)` only). |
| `stopband` | For every BOM point, `\|H(f)\| ≤ 500/999` at J3 on `[4.53 MHz, ∞)`. | **Undecided** as checked: there is no checked witness at J3, so it is not a Fail in the sense of [§7](#three-valued-results). Unformalized evidence that it fails: the J3 conversion below. The checked witness, `fastBoard_violation_db` (#10365), is about the op-amp output `voB` of `fastBoardText`: `\|H_voB(f₀)\| ≥ 10^(1.2/20)` at the fast corner and `f₀ = 28462896 / (2π) Hz`, which refutes the op-amp-output reading `\|H_voB\| ≤ 1`, not this claim. |
| `stopband-nominal` | The same at the nominal values. | Pass on `boardText`: `board_stopband_nominal` (#10362). |
| `flat`, `attenuation` | Readings: within 1 dB of DC on the pass band; 40 dB below DC on the stop band. | Not claimed. The board meets neither (#10362: flat only up to 720 kHz; 39.33 dB at 4.53 MHz, `board_stopband_violation`). |
| `no-R9` | With `R9` shorted, the nominal board exceeds `500/999` somewhere on the stop band. | Pass at `witness` strength: #10757 (on `main`, `TIDA060021Edits.lean`), gain 0.955 at the witness frequency. |
| `required` | Opening any of `C8`, `C9`, `C12`, `C13` breaks `stopband-nominal`. | Pass at `witness` strength: #10757 (on `main`, `TIDA060021Edits.lean`), gains 2.17, 3.18, 1.08, 1.14 at the witness frequency. |
| `minimal` | Every RLC-and-controlled-source circuit meeting `flat` and `attenuation` has at least 3 capacitors and inductors. | No checker yet: needs #10482 milestone 5 (degree bound) and milestone 6 (order 2 impossible for this specification; not yet proved). |

Every status above is about netlist texts that contain the terminations as lines (`boardText`,
#10365's corner texts and #10757's edited texts), not yet about the terminated netlist built
from this spec ([§5](#the-terminated-netlist-of-a-claim)). Up to element and node names,
`boardText` (the generator `V1` with `RS = 50 Ω` at `in`, and `RLOAD = 50 Ω` at `out`) is the
terminated netlist of the claims on the **nominal, unedited** board: `stable`,
`stopband-nominal`, and `passband`, `flat` and `attenuation` at the nominal point. It is not the
netlist of the other cases: a BOM corner (`fastBoardText` and the other corner texts) has
different element values, and `no-R9` and each `[[required]]` claim are about an edited netlist
(`R9` shorted, a capacitor opened), for which #10757 checks its own edited texts.

**The fast corner at J3.** #10365's corner texts probe the U1B output `voB`, not J3. At the fast
BOM corner (`fastBoardText`, `R9 = 50.399 Ω`), `fastBoard_violation_db` gives, at the exact
frequency `f₀ = 28462896 / (2π) Hz ≥ 4.53 MHz` (`le_stop_witness`),
`|H_voB(f₀)| ≥ 10^(1.2/20) > 1.148`. The node J3 (`out`) carries only `R9` and the `50 Ω` load,
so its voltage is the fixed fraction `50 / (50 + 50.399) = 50 / 100.399` of `voB` at that
corner, and

`|H_J3(f₀)| ≥ 1.148 · 50 / 100.399 > 0.5717 > 500/999 ≈ 0.5005`.

So, numerically, the corner violates `stopband` at J3 by about 1.16 dB. The divider step is
read off the netlist; it is not a Lean theorem (`TIDA060021Board.lean` says the same of the
nominal divider). It needs the corner's own `R9`: from `|H_voB| > 1` alone the bound would be
`50 / 100.399 ≈ 0.4980 < 500/999`, which does not decide it. Over the BOM box the J3 limit
`500/999` and the op-amp-output limit `1` are different claims, because `R9` varies.

Notes on the example:

- **The box is expected to make `stopband` fail.** That is a finding, not an error in the spec:
  #10365 shows that the BOM box contains a corner where the stop band at `voB` holds and one where
  it fails, and the conversion above carries the failure to J3. Once the divider step is a
  theorem about `fastBoardText` (or the corner is checked at J3 directly), the claim becomes a
  checked Fail with that witness; until then it is undecided. `stopband-nominal` keeps the
  nominal result.
- **`[[minimal]]` is about all circuits, not this one.** #10482's numerical bound for these
  readings is order 2.20 (so 3), and TI's design has four filter capacitors because of its
  all-pole choice. With `op_amp_states = "excluded"`, the OPA2810 macromodel's own capacitors and
  inductor (`CPA`, `CXA`, `LOA` per section in #10362's text) are outside the class; counting the
  design's own elements needs its subcircuit structure, so the macromodel should be a `.subckt`
  in the netlist (Q11).
- **Stop bands to `inf` and `[models]`.** The example has no `[models]` section. A finite
  `valid_up_to` on the OPA2810 macromodel would make every stop-band claim to `inf` invalid
  (Q6).

### Random-delay hiding (#11009)

A small datapath, a 4-bit S-box layer (#11009 milestone 1's client), whose registers advance only
when the clock enable `u_sel/go` is high. A generator `u_gen` seeded from a true random source
drives a slot selector `u_sel`, which inserts `0` to `15` dummy cycles before each operation. The
netlist `sbox_rd.dnl` is in the synchronous digital text of #10808; `sbox_ref.dnl` is the same
datapath without enables. Nets are named `key_0` … `key_15`, `trng_0` … `trng_15` (Q12).

```toml
# Random-delay hiding of a 4-bit S-box layer (#11009).

[design]
netlist = "sbox_rd.dnl"
format  = "digital"
secret  = ["key_*"]
seed    = ["trng_*"]

[assumptions]
seed    = { law = "uniform", independent_of = ["key_*"] }
leakage = { model = "per_cycle", dummy_cycles = "indistinguishable" }
noise   = { model = "gaussian_floor", sd = "2 mV" }

[[assert]]
name    = "same-function"
kind    = "equivalence"
gated   = "u_dp/*"
enable  = "u_sel/go"
against = { netlist = "sbox_ref.dnl" }

[[assert]]
name = "delays-secret-free"
kind = "noninterference"
from = ["key_*"]
to   = ["u_gen/*", "u_sel/*"]

[[assert]]
name            = "delay-law"
kind            = "delay_law"
signal          = "u_sel/delay_*"
slots           = 16
law             = "uniform"
peak            = "1/16"
cumulative_over = 10

[[assert]]
name   = "delays-fresh"
kind   = "joint_uniform"
signal = "u_sel/delay_*"
window = 256

[[variant]]
name       = "plain-lfsr"
substitute = { part = "u_gen", subckt = "LFSR31" }
expect     = "fails"
asserts    = ["delays-fresh"]
rationale  = "a plain 31-bit LFSR: 62 delay bits determine all later ones (#11009 milestone 3)"
```

| Claim | Means | Status today |
|---|---|---|
| `same-function` | On its enabled cycles, the gated datapath computes exactly the reference's trace, for every enable sequence. | No checker yet (#11009 milestone 1). Netlist semantics: #10808 (open), `Netlist.step`. |
| `delays-secret-free` | No path in the netlist from any key input to the generator or the selector. | No checker yet: kernel-decided reachability (#11009 milestone 2). |
| `delay-law` | With a uniform seed, each delay is uniform on 16 slots (`p̂ = 1/16`), and the sum of 10 consecutive delays has the law of a sum of independent uniform delays. | No checker yet (enumeration or the rank argument). |
| `delays-fresh` | With a uniform seed, the delay bits over 256 cycles are jointly uniform. | Matrix extraction in #10808 (open, `step_eq_mulVec`); right-inverse check: no checker yet. With a 16-bit seed and 4 delay bits per cycle this window needs entropy injection (an `entropy` assumption); as written, the claim is expected to fail, which a kernel vector `vᵀ M = 0` shows (`Cslib.LeftKernelWitness.check`). |
| `plain-lfsr` | With a plain 31-bit LFSR as generator, `delays-fresh` fails. | Sequence level: `Cslib.LinearRecurringSeq.aeval_shift_eq_of_forall_lt_two_mul_add` (62 consecutive delay bits determine the rest). Witness: a linear relation among the delay bits, from the characteristic polynomial or Berlekamp–Massey (#11040, open), checked by `Cslib.LeftKernelWitness.check` (`vᵀ M = 0`, `v ≠ 0`; soundness `Cslib.LeftKernelWitness.map_uniformOfFintype_ne`). The spec reader has no rule for this claim kind yet. |

Notes on the example:

- **`delays-fresh` as written cannot hold.** A 16-bit seed cannot make more than 16 bits jointly
  uniform, and 256 cycles of 4-bit delays are 1024 bits. The spec is left this way on purpose: it
  shows that the window is part of the claim. #11009's recommended design injects entropy, which
  the spec states as `[assumptions].entropy` with a rate, and `inputs` on `delays-fresh`.
- **No trace-count claim.** The cost of a DPA attack on this design would be a `trace_count`
  claim with `factor_at_least = "256"` (`256 = 16²`, the `p²` factor of #10862 for single
  samples, with `uses = ["delay-law", "delays-fresh", "delays-secret-free"]`). That form is
  reserved and the reader rejects it: the `p²` factor is a ratio of signal-to-noise ratios for
  fixed linear statistics (#10862), not a bound against every test, and its translation into trace
  counts is a small-correlation approximation from the literature, as #11009 milestone 5
  records. The adversary, the comparison with the undelayed design and the hypotheses are Q13.
  The `leakage` and `noise` entries are kept, as the assumptions such a claim will need.

## 10. Open questions

- **Q1. SI or SPICE numbers.** #10797 says quantities are "read exactly as rationals by the
  netlist's SI reader". `Text.value?` reads SPICE suffixes, in which `M` is milli and `meg` is
  mega. This draft reads the number with the same arithmetic but requires SI prefixes and a unit,
  and rejects SPICE suffixes. The alternative is to accept both and reject the ambiguous `M`.
- **Q2. Digital netlist format.** #10797's sketch uses a Verilog file (`aes_rd.v`). The library
  has no Verilog reader; this draft uses #10808's synchronous text (`format = "digital"`). Whether a
  Verilog subset reader is planned is open.
- **Q3. Sources and probes in the netlist.** This draft adds generators and loads from `[ports]`
  and, provisionally, keeps the DC values of the netlist's own independent sources, ignores their
  `ac` values, and ignores `.probe` lines ([§5](#the-terminated-netlist-of-a-claim)). The
  alternatives are to reject netlists with `ac` sources or probes, or to use them as ports.
- **Q4. Parameters on sources and environment.** Supply voltages and load currents can be
  `elements` of a parameter (independent sources have values). Temperature, and a load-current
  *envelope* in time (#10449), need more than a value per element and are not yet specified.
- **Q5. Overrides that add parameters.** This draft forbids an assertion's `parameters` table from
  declaring a parameter that the global section does not. Allowing it would let one assertion
  widen the box over an element the others treat as fixed.
- **Q6. Model validity and unbounded bands.** A stop band to `inf` can never be certified for a
  model with finite `valid_up_to`. Options: cap such bands at the validity limit and print that;
  require a finite band; or allow `valid_up_to` with a separate high-frequency assumption. How a
  frequency range of validity restricts time-domain claims is also open.
- **Q7. Readings that are not claimed.** `[[minimal]]` and variants refer to assertions by name,
  and some readings (`flat`, `attenuation` in the TIDA example) are useful only there. This draft
  adds `claimed = false`. The alternative is to let `[[minimal]]` carry its readings inline.
- **Q8. Where `precision` lives.** It does not change meaning, so it could move to the certificate
  bundle. #10797's checklist puts it in the spec; this draft keeps it there, documented as
  outside the statement.
- **Q9. Units of rates.** Decay rates are in `1/s`, which this draft writes as `Hz`. A separate
  symbol (`1/s`) would avoid confusing a rate with a frequency.
- **Q10. Subjects that are not netlists.** Modulators (#10568), frequency plans (#10364) and
  sampled loop models (#9896) are certified objects but not netlists. #9678's design note
  proposes typed subjects with declared semantics; this draft leaves their syntax open, and
  reserves (rejects) every kind and field that needs such a subject: `stability` with
  `domain = "sampled"`, `period` with `modulator`, `divider_range`, `average_ratio` and
  `spur_offsets`.
- **Q11. Counting reactive elements.** With a flattened macromodel, the reader cannot tell the
  macromodel's capacitors from the filter's. This draft asks for macromodels as `.subckt`
  instances when `[[minimal]]` is compared with the design.
- **Q12. Buses.** #10797's sketch writes `key[127:0]`. Net names in the netlist texts cannot
  contain brackets (`Text.isName`), so this draft uses patterns (`key_*`). A bus notation would
  need a naming convention in #10808's text first.
- **Q13. The reserved forms of `trace_count`.** This draft specifies only `any_test` with an
  absolute sample count under `gaussian_floor`, the setting of #10866's theorem. For
  `single_sample` and `factor_at_least` it must still fix: the adversary class, the advantage
  and the experiment that compares the protected design with a baseline (which design, under
  which inputs), and which hypotheses of #10862 and #11009 milestone 5 (`Cov(H, O) = 0`, the
  variance factor, the small-correlation regime, independence across traces) are fields of the
  kind, entries of `[assumptions]`, or fixed by its meaning. The meaning under `clt_bound` and
  `discrete_mixture` waits for #10769 milestone 4b.
- **Q14. Placement of this reference.** It sits next to the code that will implement it
  (`CslibFrontier/Languages/Electrical/Spec/`), like other development READMEs. The manual's
  reference chapters are frozen, and its procedure pages describe procedures, so neither fits a
  maintained language reference; a manual appendix is the alternative.
- **Q15. Reference impedances per port.** This draft requires one `z0` for all ports of a
  scattering claim, as `SatisfiesScattering` on `main` has. Different real reference impedances
  per port need a choice between power waves (`a = (V + z0 I) / (2 √z0)` per port, which keeps
  `‖S v‖ ≤ ‖v‖` equivalent to passivity) and pseudo-waves, and complex reference impedances a
  further one.
- **Q16. Time-varying element values.** `variation = "time_varying"` needs a circuit semantics
  for an element whose value changes in time (for a capacitor, `i = C v'` or `i = (C v)'`), and a
  bridge from the netlist to the matrix family `A(θ)` of `PolytopeLyapunovCert`. Until both are
  fixed, such claims are provisional. This draft claims bounds only for solutions that exist,
  as the box theorem does; whether the language should also claim existence is open.
- **Q17. Quantifier order of `robust` failures.** This draft reads `robust` as `∀ θ, ∃ a, ¬ a(θ)`
  (at every point of the box some listed assertion fails). The stronger `∃ a, ∀ θ, ¬ a(θ)` (one
  assertion fails on the whole box) is what a single-assertion whole-box certificate proves, and
  might be offered as a third strength. A related choice is that a variant's `parameters`
  replaces, rather than refines, each listed assertion's own override.
