/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.IbisText
public import CslibFrontier.Languages.Electrical.NetlistPrint
import CslibFrontier.Foundations.Control.Except
import Mathlib.Data.List.TakeWhile

/-!
# Printing IBIS files, with a round-trip theorem

A printer `Cslib.Electrical.Ibis.print` for the data read by `Cslib.Electrical.Ibis.parse`, and
the theorem that the reader reads back what the printer writes, with no notes:
`parse (print F) = .ok ⟨F, []⟩` for every `F` in the printable form
(`Cslib.Electrical.Ibis.parse_print`). This is one direction only: it is not proved that every
file the reader returns is printable, so the theorem applies to a file once `isPrintable` is
checked (it is decidable). For such a file the reader drops out of the trusted base of a result
stated about its printed text: what remains is this printer, which writes one line per keyword
and per row.

**The text.** `print F` writes `[IBIS Ver]` with the version, then for each component the lines
`[Component] name`, `[Package]` with the rows `R_pkg`, `L_pkg`, `C_pkg`, and `[Pin] signal_name
model_name R_pin L_pin C_pin` with a row per pin; for each model the line `[Model] name`, the rows
`Model_type` and `C_comp`, then the keywords present among `[Voltage Range]`, `[Pulldown]`,
`[Pullup]`, `[GND Clamp]`, `[POWER Clamp]` and `[Ramp]`, in this order, and its waveforms; and
`[End]`. Rows are indented by a space, words are separated by single spaces, and values are
written by `Cslib.Electrical.Text.printValue` (an integer, then `e-k`), without scaling factors;
`NA` stands for a missing value. Ignored keywords are not printed; in particular the `[Copyright]`
text, which IBIS 8.0 §4 (p. 33) requires to be kept verbatim in derivative models, is not written,
so a printed file is not a derivative model in that sense.

**The printable form** (`Cslib.Electrical.Ibis.IbisFile.isPrintable`): the version is one of
`Cslib.Electrical.Ibis.versions`; names are words of printable ASCII characters other than `|`
(a component name: such words separated by single spaces); every value has a decimal expansion
(`Cslib.Electrical.Text.isDecimal`); and every waveform's fixture is as §6.1 requires
(`Cslib.Electrical.Ibis.fixtureOk`).

## Implementation notes

The printer (`print`) is structured in two stages: `toBlocks` translates an `IbisFile` into the
parser's intermediate `Block` representation, and `blockLines` renders each block as a keyword line
followed by space-indented rows. The round-trip proof (`parse_print`) inverts the parser pipeline
in reverse order:

1. **Values and rows**: decimal rationals (`isDecimal`), corners, table rows, and ramp slopes are
   read back by `value?`, `corners`, `tableRow`, and `slopeCorners`.
2. **Lexing and grouping**: the `Prop`-valued invariants `GoodChar`, `Good`, `LineOk`,
   `RowWordsOk`, and `BlockOk` track the character, word, line, and block conditions needed for
   `lines`, `lex`, and `group` to recover `toBlocks F`.
3. **Sections and file assembly**: `untilEnd`, `sectionize`, `readSection`, and `readBlocks`
   invert `toBlocks`, using `ModelTypeNameOk`, `FixtureParamNameOk`, `KwNameOk`, and
   `SectionSubKw` to discharge keyword and subparameter lookups without positional projections.

## Main definitions

* `Cslib.Electrical.Ibis.print`, `Cslib.Electrical.Ibis.IbisFile.isPrintable`.

## Main statements

* `Cslib.Electrical.Ibis.parse_print`: the round trip.
-/

@[expose] public section

namespace Cslib.Electrical.Ibis

/-- The words of a component name. -/
def nameWords (n : List Char) : List (List Char) := Text.splitBy (· == ' ') n

end Cslib.Electrical.Ibis

end

/-! The printer's definitions are public but not exposed: only `print` and the printable form
are interfaces, so the helpers that only `print` uses are private. -/

public section

namespace Cslib.Electrical.Ibis

open Cslib.Electrical.Text (printValue isDecimal)

/-! ### The printer -/

/-- The text of an entry: `NA` or the value. -/
private def printCell : Option ℚ → List Char
  | none => "NA".toList
  | some q => printValue q

/-- The text of a ramp rate, `dv/dt`. -/
private def printSlope (s : Slope) : List Char := printValue s.dv ++ '/' :: printValue s.dt

/-- The text of a ramp rate or `NA`. -/
private def printSlopeCell : Option Slope → List Char
  | none => "NA".toList
  | some s => printSlope s

/-- The words `typ min max`. -/
private def cornersWords (c : Corners) : List (List Char) :=
  [printValue c.typ, printCell c.min, printCell c.max]

/-- The words of a table row. -/
private def rowWords (r : TableRow) : List (List Char) :=
  [printValue r.x, printCell r.typ, printCell r.min, printCell r.max]

/-- The words of ramp rates `typ min max`. -/
private def slopeWords (s : SlopeCorners) : List (List Char) :=
  [printSlope s.typ, printSlopeCell s.min, printSlopeCell s.max]

/-- The row named `n` with the words `f a`, if `a` is present. -/
private def optRow {α : Type} (n : String) (f : α → List (List Char)) :
    Option α → List (List (List Char))
  | none => []
  | some a => [n.toList :: f a]

/-- The rows of `[Ramp]`. -/
private def rampRows (r : Ramp) : List (List (List Char)) :=
  optRow "dV/dt_r" slopeWords r.rise ++ optRow "dV/dt_f" slopeWords r.fall ++
    optRow "R_load" (fun q => [printValue q]) r.rLoad

/-- The words of a fixture row. -/
private def fixtureWords (f : FixtureValue) : List (List Char) :=
  [f.param.name.toList, printValue f.value]

/-- The block of a waveform. -/
private def waveformBlock (w : Waveform) : Block :=
  ⟨if w.rising then .risingWaveform else .fallingWaveform, [],
    w.fixture.map fixtureWords ++ w.table.map rowWords⟩

/-- The block of a table. -/
private def tableBlock (k : Kw) (t : List TableRow) : Block := ⟨k, [], t.map rowWords⟩

/-- The first block of a model: `[Model] name` with the rows `Model_type` and `C_comp`. -/
private def modelHead (m : Model) : Block :=
  ⟨.model, [m.name], [["Model_type".toList, m.modelType.name.toList],
    "C_comp".toList :: cornersWords m.cComp]⟩

/-- The blocks of a model's keywords other than its waveforms. -/
private def modelTables (m : Model) : List Block :=
  (m.voltageRange.map fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block)).toList ++
    (m.pulldown.map (tableBlock .pulldown)).toList ++ (m.pullup.map (tableBlock .pullup)).toList ++
    (m.gndClamp.map (tableBlock .gndClamp)).toList ++
    (m.powerClamp.map (tableBlock .powerClamp)).toList ++
    (m.ramp.map fun r => (⟨.ramp, [], rampRows r⟩ : Block)).toList

/-- The other blocks of a model. -/
private def modelSubs (m : Model) : List Block := modelTables m ++ m.waveforms.map waveformBlock

/-- The words of a pin row. -/
private def pinWords (p : Pin) : List (List Char) :=
  [p.name, p.signal, p.model] ++ match p.package with
    | none => []
    | some pp => [printCell pp.r, printCell pp.l, printCell pp.c]

/-- The columns of `[Pin]`, as printed. -/
private def pinHeader : List (List Char) :=
  ["signal_name".toList, "model_name".toList, "R_pin".toList, "L_pin".toList, "C_pin".toList]

/-- The first block of a component, `[Component] name`. -/
private def componentHead (c : Component) : Block := ⟨.component, nameWords c.name, []⟩

/-- The other blocks of a component: `[Package]` and `[Pin]`. -/
private def componentSubs (c : Component) : List Block :=
  [⟨.package, [], ["R_pkg".toList :: cornersWords c.package.r,
      "L_pkg".toList :: cornersWords c.package.l, "C_pkg".toList :: cornersWords c.package.c]⟩,
    ⟨.pin, pinHeader, c.pins.map pinWords⟩]

/-- The first block of a section. -/
private def sectionHead : Section → Block
  | .component c => componentHead c
  | .model m => modelHead m

/-- The other blocks of a section. -/
private def sectionSubs : Section → List Block
  | .component c => componentSubs c
  | .model m => modelSubs m

/-- The blocks of a section. -/
private def sectionBlocks (s : Section) : List Block := sectionHead s :: sectionSubs s

/-- The blocks of a file. -/
private def toBlocks (F : IbisFile) : List Block :=
  ⟨.ibisVer, [F.version], []⟩ :: (F.sections.flatMap sectionBlocks ++ [⟨.end_, [], []⟩])

/-- The lines of a block: the keyword with its arguments, then its rows, indented. -/
private def blockLines (b : Block) : List (List Char) :=
  ('[' :: b.kw.name.toList ++ ']' :: ' ' :: [' '].intercalate b.args) ::
    b.rows.map fun r => ' ' :: [' '].intercalate r

/-- **The printer.** -/
def print (F : IbisFile) : String :=
  String.ofList (((toBlocks F).flatMap blockLines).flatMap (· ++ ['\n']))

end Cslib.Electrical.Ibis

end

@[expose] public section

namespace Cslib.Electrical.Ibis

open Cslib.Electrical.Text (printValue isDecimal)

/-! ### The printable form -/

/-- Whether a word is printed as itself: nonempty, of printable ASCII characters other than the
space and `|`. -/
def wordOk (w : List Char) : Bool :=
  !w.isEmpty && w.all fun c => isAsciiChar c && !Text.isBlank c && c != '\n' && c != '|'

/-- Whether an entry is printable. -/
def cellOk : Option ℚ → Bool
  | none => true
  | some q => isDecimal q

/-- Whether a quantity is printable. -/
def cornersOk (c : Corners) : Bool := isDecimal c.typ && cellOk c.min && cellOk c.max

/-- Whether a table row is printable. -/
def rowOk (r : TableRow) : Bool := isDecimal r.x && cellOk r.typ && cellOk r.min && cellOk r.max

/-- Whether a ramp rate is printable. -/
def slopeOk (s : Slope) : Bool := isDecimal s.dv && isDecimal s.dt

/-- Whether ramp rates are printable. -/
def slopeCornersOk (s : SlopeCorners) : Bool :=
  slopeOk s.typ && s.min.all slopeOk && s.max.all slopeOk

/-- Whether ramp data are printable. -/
def rampOk (r : Ramp) : Bool := r.rise.all slopeCornersOk && r.fall.all slopeCornersOk &&
  r.rLoad.all isDecimal

/-- Whether a waveform is printable. -/
def waveformOk (w : Waveform) : Bool :=
  fixtureOk w.fixture && w.fixture.all (isDecimal ·.value) && w.table.all rowOk

/-- Whether a model is printable. -/
def Model.isPrintable (m : Model) : Bool :=
  wordOk m.name && cornersOk m.cComp && m.voltageRange.all cornersOk &&
    m.pulldown.all (·.all rowOk) && m.pullup.all (·.all rowOk) &&
    m.gndClamp.all (·.all rowOk) && m.powerClamp.all (·.all rowOk) && m.ramp.all rampOk &&
    m.waveforms.all waveformOk

/-- Whether a pin is printable. -/
def pinOk (p : Pin) : Bool :=
  wordOk p.name && wordOk p.signal && wordOk p.model &&
    p.package.all fun pp => cellOk pp.r && cellOk pp.l && cellOk pp.c

/-- Whether a component is printable. -/
def Component.isPrintable (c : Component) : Bool :=
  (nameWords c.name).all wordOk && cornersOk c.package.r && cornersOk c.package.l &&
    cornersOk c.package.c && c.pins.all pinOk

/-- Whether a section is printable. -/
def Section.isPrintable : Section → Bool
  | .component c => c.isPrintable
  | .model m => m.isPrintable

/-- **The printable form**: see the module documentation. -/
def IbisFile.isPrintable (F : IbisFile) : Bool :=
  versions.contains F.version && F.sections.all Section.isPrintable

/-! ### Values are read back -/

section RoundTrip

open Cslib.Electrical.Text (IsWord words_line printValue_chars isWord_printValue lines_flatMap
  splitBy_eq_splitOnP isBlank words lines splitBy isNumChar mem_intercalate)

/-- A character that is not a digit, `-` or `e` does not occur in a printed value. -/
private theorem not_mem_printValue {c : Char} (hd : c.isDigit = false)
    (hminus : c ≠ '-') (he : c ≠ 'e') (q : ℚ) : c ∉ printValue q := by
  intro hc
  rcases printValue_chars c hc with h' | h' | h'
  · exact absurd h' (by simp [hd])
  · exact hminus h'
  · exact he h'

private theorem isNumChar_printValue (q : ℚ) : ∀ c ∈ printValue q, isNumChar c = true := by
  intro c hc
  rcases printValue_chars c hc with h | rfl | rfl
  · simp [isNumChar, h]
  · rfl
  · rfl

section ValueRoundTrip

variable {q : ℚ}

/-- **Values are read back.** -/
theorem value?_printValue (hq : isDecimal q = true) : value? (printValue q) = some q := by
  have h1 : (printValue q).takeWhile isNumChar = printValue q :=
    List.takeWhile_eq_self_iff.2 (isNumChar_printValue q)
  have h2 : (printValue q).dropWhile isNumChar = [] :=
    List.dropWhile_eq_nil_iff.2 (isNumChar_printValue q)
  simp [value?, h1, h2, Text.value?_printValue hq, unitScale?]

private theorem val_printValue (hq : isDecimal q = true) : val (printValue q) = .ok q := by
  simp [val, value?_printValue hq]

end ValueRoundTrip

private theorem isNA_of {w : List Char} (hN : 'N' ∉ w) (hn : 'n' ∉ w) : isNA w = false := by
  unfold isNA
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [← h] at hN hn
  · exact hN (by decide)
  · exact hN (by decide)
  · exact hn (by decide)
  · exact hn (by decide)

private theorem isNA_printValue (q : ℚ) : isNA (printValue q) = false :=
  isNA_of (not_mem_printValue (by decide) (by decide) (by decide) q)
    (not_mem_printValue (by decide) (by decide) (by decide) q)

private theorem cell_printCell {o : Option ℚ} (h : cellOk o = true) :
    cell (printCell o) = .ok o := by
  cases o with
  | none => rfl
  | some q => simp [cell, printCell, isNA_printValue, val_printValue (by simpa [cellOk] using h)]

private theorem not_mem_printSlope {c : Char} (hd : c.isDigit = false)
    (hminus : c ≠ '-') (he : c ≠ 'e') (hslash : c ≠ '/') (s : Slope) :
    c ∉ printSlope s := by
  simp only [printSlope, List.mem_append, List.mem_cons, not_or]
  exact ⟨not_mem_printValue hd hminus he _, hslash, not_mem_printValue hd hminus he _⟩

private theorem slope_printSlope {s : Slope} (h : slopeOk s = true) :
    slope (printSlope s) = .ok s := by
  simp only [slopeOk, Bool.and_eq_true] at h
  obtain ⟨hdv, hdt⟩ := h
  -- Neither printed rational contains the `/` separator.
  have hsep : ∀ x ∈ printValue s.dv, (x == '/') = false := fun x hx => by
    have hnot := not_mem_printValue (c := '/') (by decide) (by decide) (by decide) s.dv
    exact beq_eq_false_iff_ne.2 fun h' => hnot (h' ▸ hx)
  have hsep' : ∀ x ∈ printValue s.dt, (x == '/') = false := fun x hx => by
    have hnot := not_mem_printValue (c := '/') (by decide) (by decide) (by decide) s.dt
    exact beq_eq_false_iff_ne.2 fun h' => hnot (h' ▸ hx)
  -- Splitting on `/` recovers the two printed values cleanly.
  have hs : splitBy (· == '/') (printSlope s) = [printValue s.dv, printValue s.dt] := by
    rw [splitBy_eq_splitOnP, printSlope,
      List.splitOnP_append_cons_of_forall_mem hsep _ (by decide)]
    simpa using List.splitOnP_eq_singleton hsep'
  simp [slope, hs, val_printValue hdv, val_printValue hdt]

private theorem slopeCell_printSlopeCell {o : Option Slope} (h : o.all slopeOk = true) :
    slopeCell (printSlopeCell o) = .ok o := by
  cases o with
  | none => rfl
  | some s =>
    have hna : isNA (printSlope s) = false :=
      isNA_of (not_mem_printSlope (by decide) (by decide) (by decide) (by decide) s)
        (not_mem_printSlope (by decide) (by decide) (by decide) (by decide) s)
    simp [slopeCell, printSlopeCell, hna, slope_printSlope (by simpa using h)]

private theorem corners_cornersWords {c : Corners} (h : cornersOk c = true) :
    corners (cornersWords c) = .ok c := by
  simp only [cornersOk, Bool.and_eq_true] at h
  obtain ⟨⟨htyp, hmin⟩, hmax⟩ := h
  simp [corners, cornersWords, val_printValue htyp, cell_printCell hmin, cell_printCell hmax]

private theorem tableRow_rowWords {r : TableRow} (h : rowOk r = true) :
    tableRow (rowWords r) = .ok r := by
  simp only [rowOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx, htyp⟩, hmin⟩, hmax⟩ := h
  simp [tableRow, rowWords, val_printValue hx, cell_printCell htyp,
    cell_printCell hmin, cell_printCell hmax]

private theorem slopeCorners_slopeWords {s : SlopeCorners} (h : slopeCornersOk s = true) :
    slopeCorners (slopeWords s) = .ok s := by
  simp only [slopeCornersOk, Bool.and_eq_true] at h
  obtain ⟨⟨htyp, hmin⟩, hmax⟩ := h
  simp [slopeCorners, slopeWords, slope_printSlope htyp, slopeCell_printSlopeCell hmin,
    slopeCell_printSlopeCell hmax]

private theorem dropEq_cons {w : List Char} (h : w ≠ ['=']) (ws : List (List Char)) :
    dropEq (w :: ws) = w :: ws := by
  simp [dropEq, h]

private theorem printValue_ne_eq (q : ℚ) : printValue q ≠ ['='] := fun h =>
  not_mem_printValue (c := '=') (by decide) (by decide) (by decide) q
    (h ▸ List.mem_singleton_self _)

private theorem printSlope_ne_eq (s : Slope) : printSlope s ≠ ['='] := fun h =>
  not_mem_printSlope (c := '=') (by decide) (by decide) (by decide) (by decide) s
    (h ▸ List.mem_singleton_self _)

private theorem optionMapM_map {α β γ : Type} {f : β → Except String γ} {g : α → β}
    {h : α → γ} {o : Option α} (hf : ∀ a ∈ o, f (g a) = .ok (h a)) :
    (o.map g).mapM f = .ok (o.map h) := by
  cases o with
  | none => rfl
  | some a => simp [hf a rfl]

/-! ### Lines and words -/

/-- A printable ASCII character allowed inside an IBIS word: non-blank, not a newline, and not the
default comment delimiter `|`. -/
private structure GoodChar (c : Char) : Prop where
  /-- The character is valid IBIS ASCII. -/
  ascii : isAsciiChar c = true
  /-- The character is not whitespace (`' '`, `'\t'`, `'\r'`). -/
  not_blank : isBlank c = false
  /-- The character is not a line feed. -/
  ne_newline : c ≠ '\n'
  /-- The character is not the default comment delimiter `|`. -/
  ne_bar : c ≠ '|'

/-- A word that the printer writes and the reader reads back. -/
private structure Good (w : List Char) : Prop where
  /-- The word is non-empty. -/
  ne_nil : w ≠ []
  /-- Every character of the word satisfies `GoodChar`. -/
  char_ok : ∀ c ∈ w, GoodChar c

private theorem good_of_wordOk {w : List Char} (h : wordOk w = true) : Good w := by
  simp only [wordOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  refine ⟨h.1, fun c hc => ?_⟩
  have hch := h.2 c hc
  simp only [bne_iff_ne, ne_eq] at hch
  obtain ⟨⟨⟨hascii, hblank⟩, hnl⟩, hbar⟩ := hch
  exact ⟨hascii, hblank, hnl, hbar⟩

private theorem isWord_of_good {w : List Char} (h : Good w) : IsWord w :=
  ⟨h.ne_nil, fun c hc => ⟨(h.char_ok c hc).not_blank, (h.char_ok c hc).ne_newline⟩⟩

private theorem goodChar_of_isDigit {c : Char} (h : c.isDigit = true) : GoodChar c := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlo : 48 ≤ c.val.toNat := h.1
  have hhi : c.val.toNat ≤ 57 := h.2
  have hne : ∀ d : Char, d.val.toNat < 48 ∨ 57 < d.val.toNat → c ≠ d := by
    rintro d (hd | hd) rfl <;> omega
  refine ⟨?_, ?_, hne '\n' (by decide), hne '|' (by decide)⟩
  · -- ASCII digits (`48..57`) lie inside printable ASCII (`32..126`).
    simp only [isAsciiChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl <| Or.inl <| Or.inl ⟨show 32 ≤ c.val.toNat by omega,
      show c.val.toNat ≤ 126 by omega⟩
  · simp [isBlank, hne ' ' (by decide), hne '\t' (by decide), hne '\r' (by decide)]

private theorem good_printValue {q : ℚ} (hq : isDecimal q = true) : Good (printValue q) := by
  refine ⟨(isWord_printValue hq).1, fun c hc => ?_⟩
  rcases printValue_chars c hc with h | rfl | rfl
  · exact goodChar_of_isDigit h
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩

private theorem good_printCell {o : Option ℚ} (h : cellOk o = true) : Good (printCell o) := by
  cases o with
  | none => exact good_of_wordOk (by decide)
  | some q => exact good_printValue (by simpa [cellOk] using h)

private theorem good_printSlope {s : Slope} (h : slopeOk s = true) : Good (printSlope s) := by
  simp only [slopeOk, Bool.and_eq_true] at h
  obtain ⟨hdv, hdt⟩ := h
  refine ⟨by simp [printSlope], fun c hc => ?_⟩
  simp only [printSlope, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc
  · exact (good_printValue hdv).char_ok c hc
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact (good_printValue hdt).char_ok c hc

private theorem good_printSlopeCell {o : Option Slope} (h : o.all slopeOk = true) :
    Good (printSlopeCell o) := by
  cases o with
  | none => exact good_of_wordOk (by decide)
  | some s => exact good_printSlope (by simpa using h)

/-- A line the printer writes: ASCII, without `|` and line breaks. -/
private structure LineOk (l : List Char) : Prop where
  /-- Every character on the line is valid IBIS ASCII. -/
  ascii : ∀ c ∈ l, isAsciiChar c = true
  /-- No line feed appears inside the line. -/
  ne_newline : ∀ c ∈ l, c ≠ '\n'
  /-- No `|` comment delimiter appears on the line. -/
  ne_bar : ∀ c ∈ l, c ≠ '|'

private theorem LineOk.cons {c : Char} (ha : isAsciiChar c = true) (hn : c ≠ '\n') (hb : c ≠ '|')
    {l : List Char} (hl : LineOk l) : LineOk (c :: l) :=
  ⟨fun x hx => (List.mem_cons.1 hx).elim (· ▸ ha) (hl.ascii x),
    fun x hx => (List.mem_cons.1 hx).elim (· ▸ hn) (hl.ne_newline x),
    fun x hx => (List.mem_cons.1 hx).elim (· ▸ hb) (hl.ne_bar x)⟩

private theorem LineOk.append {l₁ l₂ : List Char} (h₁ : LineOk l₁) (h₂ : LineOk l₂) :
    LineOk (l₁ ++ l₂) :=
  ⟨fun x hx => (List.mem_append.1 hx).elim (h₁.ascii x) (h₂.ascii x),
    fun x hx => (List.mem_append.1 hx).elim (h₁.ne_newline x) (h₂.ne_newline x),
    fun x hx => (List.mem_append.1 hx).elim (h₁.ne_bar x) (h₂.ne_bar x)⟩

private theorem LineOk.of_goodChar_or_space {l : List Char}
    (h : ∀ c ∈ l, GoodChar c ∨ c = ' ') : LineOk l :=
  ⟨fun c hc => (h c hc).elim GoodChar.ascii (· ▸ by decide),
    fun c hc => (h c hc).elim GoodChar.ne_newline (· ▸ by decide),
    fun c hc => (h c hc).elim GoodChar.ne_bar (· ▸ by decide)⟩

private theorem lineOk_intercalate {ws : List (List Char)} (h : ∀ w ∈ ws, Good w) :
    LineOk (' ' :: [' '].intercalate ws) :=
  LineOk.of_goodChar_or_space fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact .inr rfl
    · rcases mem_intercalate hc with rfl | ⟨w, hw, hcw⟩
      · exact .inr rfl
      · exact .inl ((h w hw).char_ok c hcw)

/-- The words of a printed row or argument list. -/
private theorem words_blank_line {ws : List (List Char)} (h : ∀ w ∈ ws, Good w) :
    words (' ' :: [' '].intercalate ws) = ws := by
  have : words (' ' :: [' '].intercalate ws) = words ([' '].intercalate ws) := by
    simp [words, splitBy, isBlank]
  rw [this, words_line fun w hw => isWord_of_good (h w hw)]

/-- Properties of a recognised keyword name needed for printing and re-lexing. -/
private structure KwNameOk (k : Kw) : Prop where
  /-- The keyword name characters form a valid line. -/
  line_ok : LineOk k.name.toList
  /-- The keyword name contains no closing bracket `]`. -/
  ne_rbracket : ∀ c ∈ k.name.toList, c ≠ ']'
  /-- No recognised keyword normalizes to `[Comment Char]`. -/
  not_commentChar : (normKw k.name.toList == "comment char".toList) = false
  /-- Lookup by printed name recovers `k`. -/
  ofName?_eq : Kw.ofName? k.name.toList = some k

private theorem kwNameOk (k : Kw) : KwNameOk k := by
  have hascii : k.name.toList.all isAsciiChar = true := by cases k <;> decide
  have hnl : k.name.toList.all (· != '\n') = true := by cases k <;> decide
  have hbar : k.name.toList.all (· != '|') = true := by cases k <;> decide
  have hrbr : k.name.toList.all (· != ']') = true := by cases k <;> decide
  have hnotcc : (normKw k.name.toList == "comment char".toList) = false := by cases k <;> decide
  have hof : Kw.ofName? k.name.toList = some k := by cases k <;> decide
  exact
    ⟨⟨fun c hc => List.all_eq_true.1 hascii c hc,
      fun c hc => bne_iff_ne.1 (List.all_eq_true.1 hnl c hc),
      fun c hc => bne_iff_ne.1 (List.all_eq_true.1 hbar c hc)⟩,
      fun c hc => bne_iff_ne.1 (List.all_eq_true.1 hrbr c hc), hnotcc, hof⟩

/-- A non-empty row whose words are all printable. -/
private structure RowWordsOk (r : List (List Char)) : Prop where
  /-- The row has at least one word. -/
  ne_nil : r ≠ []
  /-- Every word in the row is printable. -/
  word_ok : ∀ w ∈ r, Good w

/-- A block whose lines the reader reads back. -/
private structure BlockOk (b : Block) : Prop where
  /-- Every argument word on the keyword line is printable. -/
  args_ok : ∀ a ∈ b.args, Good a
  /-- Every body row is non-empty and made of printable words. -/
  rows_ok : ∀ r ∈ b.rows, RowWordsOk r

private theorem lineOk_blockLines {b : Block} (hb : BlockOk b) :
    ∀ l ∈ blockLines b, LineOk l := by
  intro l hl
  simp only [blockLines, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨r, hr, rfl⟩
  · rw [List.cons_append]
    exact ((kwNameOk b.kw).line_ok.cons (by decide) (by decide) (by decide)).append
      ((lineOk_intercalate hb.args_ok).cons (by decide) (by decide) (by decide))
  · exact lineOk_intercalate (hb.rows_ok r hr).word_ok

private theorem stripComment_of {l : List Char} (h : LineOk l) : stripComment '|' l = l :=
  List.takeWhile_eq_self_iff.2 fun c hc => bne_iff_ne.2 (h.ne_bar c hc)

private theorem bracket?_kwLine (k : Kw) (r : List Char) :
    bracket? ('[' :: k.name.toList ++ ']' :: r) = some (k.name.toList, r) := by
  have hp : ∀ c ∈ k.name.toList, (c != ']') = true := fun c hc =>
    bne_iff_ne.2 ((kwNameOk k).ne_rbracket c hc)
  simp only [List.cons_append, bracket?, List.dropWhile_append_of_pos hp,
    List.takeWhile_append_of_pos hp]
  simp

/-- The items of a block. -/
private def blockItems (b : Block) : List Item := .kw b.kw b.args :: b.rows.map .row

private theorem lex_rows (seen ended : Bool) (rest : List (List Char)) :
    ∀ {rows : List (List (List Char))}, (∀ r ∈ rows, RowWordsOk r) →
      lex '|' seen ended ((rows.map fun r => ' ' :: [' '].intercalate r) ++ rest) =
        (lex '|' seen ended rest >>= fun is => .ok (rows.map .row ++ is))
  | [], _ => by simp
  | r :: rows, h => by
    have hr := h r List.mem_cons_self
    have ih := lex_rows seen ended rest fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    have hl := lineOk_intercalate hr.word_ok
    obtain ⟨w, r', rfl⟩ := List.exists_cons_of_ne_nil hr.ne_nil
    rw [List.map_cons, List.cons_append, lex]
    simp only [bracket?, stripComment_of hl, words_blank_line hr.word_ok, List.head?_cons]
    simp only [ih]
    cases lex '|' seen ended rest <;> rfl

private theorem lex_blocks : ∀ {bs : List Block}, (∀ b ∈ bs, BlockOk b) → ∀ seen ended : Bool,
    lex '|' seen ended (bs.flatMap blockLines ++ [[]]) = .ok (bs.flatMap blockItems)
  | [], _, _, _ => rfl
  | b :: bs, h, seen, ended => by
    have hb := h b List.mem_cons_self
    have ih := lex_blocks fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    have hl := lineOk_blockLines hb _ List.mem_cons_self
    -- Expose the keyword line followed by its indented rows and the remaining blocks.
    have e : (b :: bs).flatMap blockLines ++ [[]] =
        ('[' :: b.kw.name.toList ++ ']' :: ' ' :: [' '].intercalate b.args) ::
          ((b.rows.map fun r => ' ' :: [' '].intercalate r) ++
            (bs.flatMap blockLines ++ [[]])) := by
      simp [blockLines]
    rw [e, lex, bracket?_kwLine, stripComment_of hl, bracket?_kwLine]
    have hkw := kwNameOk b.kw
    simp only [hkw.not_commentChar, hkw.ofName?_eq, kwOf, lex_rows true _ _ hb.rows_ok, ih,
      Bool.false_eq_true, ↓reduceIte]
    simp [words_blank_line hb.args_ok, blockItems]

private theorem group_rows (is : List Item) :
    ∀ rows : List (List (List Char)),
      group (rows.map .row ++ is) = (rows ++ (group is).1, (group is).2)
  | [] => rfl
  | r :: rows => by
    simp only [List.map_cons, List.cons_append, group, group_rows is rows]

private theorem group_blocks : ∀ bs : List Block, group (bs.flatMap blockItems) = ([], bs)
  | [] => rfl
  | ⟨k, a, rows⟩ :: bs => by
    simp only [List.flatMap_cons, blockItems, List.cons_append, group, group_rows,
      group_blocks bs, List.append_nil]

/-! ### Blocks -/

private theorem untilEnd_append : ∀ {bs : List Block}, (∀ b ∈ bs, b.kw ≠ .end_) →
    untilEnd (bs ++ [⟨.end_, [], []⟩]) = .ok bs
  | [], _ => rfl
  | b :: bs, h => by
    have hb : (b.kw == .end_) = false := beq_eq_false_iff_ne.2 (h b List.mem_cons_self)
    have ih := untilEnd_append fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    simp [untilEnd, hb, ih]

private theorem sectionize_subs (rest : List Block) :
    ∀ {subs : List Block}, (∀ b ∈ subs, b.kw.opens = false) →
      sectionize (subs ++ rest) = (subs ++ (sectionize rest).1, (sectionize rest).2)
  | [], _ => rfl
  | b :: subs, h => by
    have ih := sectionize_subs rest fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    simp [sectionize, ih, h b List.mem_cons_self]

private theorem sectionHead_opens (s : Section) : (sectionHead s).kw.opens = true := by
  cases s <;> rfl

private theorem waveformBlock_kw (w : Waveform) :
    (waveformBlock w).kw = .risingWaveform ∨ (waveformBlock w).kw = .fallingWaveform := by
  unfold waveformBlock
  cases w.rising <;> simp

private theorem modelSubs_kw {m : Model} {b : Block} (hb : b ∈ modelSubs m) :
    b.kw.isModelData = true := by
  simp only [modelSubs, modelTables, List.mem_append, Option.mem_toList,
    Option.map_eq_some_iff, List.mem_map] at hb
  rcases hb with (((((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) |
    ⟨_, -, rfl⟩) | ⟨w, -, rfl⟩
  all_goals try rfl
  rcases waveformBlock_kw w with h | h <;> rw [h] <;> rfl

/-- Properties of keywords emitted inside a section body. -/
private structure SectionSubKw (k : Kw) : Prop where
  /-- Sub-block keywords do not open a new section. -/
  not_opens : k.opens = false
  /-- Sub-block keywords are never `[End]`. -/
  ne_end : k ≠ .end_
  /-- Sub-block keywords are never `[IBIS Ver]`. -/
  ne_ibisVer : k ≠ .ibisVer

private theorem sectionSubs_kw (s : Section) :
    ∀ b ∈ sectionSubs s, SectionSubKw b.kw := by
  cases s with
  | component c =>
    intro b hb
    simp only [sectionSubs, componentSubs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨rfl, by simp, by simp⟩
    · exact ⟨rfl, by simp, by simp⟩
  | model m =>
    intro b hb
    have h := modelSubs_kw hb
    revert h
    cases b.kw <;> intro h <;> first | contradiction | exact ⟨rfl, by decide, by decide⟩

private theorem sectionize_sections : ∀ ss : List Section,
    sectionize (ss.flatMap sectionBlocks) = ([], ss.map fun s => (sectionHead s, sectionSubs s))
  | [] => rfl
  | s :: ss => by
    have hsubs := sectionize_subs (ss.flatMap sectionBlocks)
      fun b hb => (sectionSubs_kw s b hb).not_opens
    simp [sectionBlocks, sectionize, hsubs, sectionize_sections ss, sectionHead_opens]

/-! ### Components -/

private theorem dropEq_cornersWords (c : Corners) : dropEq (cornersWords c) = cornersWords c :=
  dropEq_cons (printValue_ne_eq _) _

private theorem package_print {p : Package}
    (hr : cornersOk p.r = true) (hl : cornersOk p.l = true) (hc : cornersOk p.c = true) :
    package ⟨.package, [], ["R_pkg".toList :: cornersWords p.r,
      "L_pkg".toList :: cornersWords p.l, "C_pkg".toList :: cornersWords p.c]⟩ = .ok p := by
  simp +decide [package, noArgs, rowNotes, rowNote, needRow, rowArgs, dropEq_cornersWords,
    corners_cornersWords hr, corners_cornersWords hl, corners_cornersWords hc]

private theorem pinRow_pinWords {p : Pin} (h : pinOk p = true) :
    pinRow ["R_pin".toList, "L_pin".toList, "C_pin".toList] (pinWords p) = .ok p := by
  rcases p with ⟨n, s, m, _ | ⟨r, l, c⟩⟩
  · rfl
  · simp only [pinOk, Bool.and_eq_true, Option.all_some] at h
    obtain ⟨⟨⟨-, -⟩, -⟩, ⟨hr, hl⟩, hc⟩ := h
    simp +decide [pinRow, pinWords, pinPackage, cell_printCell hr, cell_printCell hl,
      cell_printCell hc]

private theorem pins_print {ps : List Pin} (h : ∀ p ∈ ps, pinOk p = true) :
    pins ⟨.pin, pinHeader, ps.map pinWords⟩ = .ok ps := by
  have hm := Except.mapM_eq_ok_map (g := fun p => p)
    (f := pinRow ["R_pin".toList, "L_pin".toList, "C_pin".toList] ∘ pinWords)
    fun p hp => pinRow_pinWords (h p hp)
  simpa +decide [pins, pinHeader] using hm

private theorem intercalate_nameWords (n : List Char) : [' '].intercalate (nameWords n) = n := by
  rw [nameWords, splitBy_eq_splitOnP, ← List.splitOn_eq_splitOnP]
  exact List.intercalate_splitOn ' '

private theorem readSection_component {c : Component} (h : c.isPrintable = true) :
    readSection (componentHead c, componentSubs c) = .ok (.component c, []) := by
  simp only [Component.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨-, hr⟩, hl⟩, hc⟩, hp⟩ := h
  have hne : (nameWords c.name).isEmpty = false := by
    simp [nameWords, splitBy_eq_splitOnP, List.splitOnP_ne_nil]
  have hpk := package_print hr hl hc
  simp only [String.reduceToList] at hpk
  simp +decide [readSection, componentHead, componentSubs, readComponent, hne,
    checkBlocks, rowNotes, once, hpk, pins_print hp, intercalate_nameWords, blockNotes]

/-! ### Models -/

/-- Properties of a printed `ModelType` name needed for round-trip parsing. -/
private structure ModelTypeNameOk (t : ModelType) : Prop where
  /-- The name is never `"="`, so `dropEq` leaves it untouched. -/
  ne_eq : t.name.toList ≠ ['=']
  /-- Lookup by name recovers `t`. -/
  ofName?_eq : ModelType.ofName? t.name.toList = some t
  /-- The name is a valid printable word. -/
  word_ok : wordOk t.name.toList = true

private theorem modelTypeNameOk (t : ModelType) : ModelTypeNameOk t := by
  cases t <;> exact ⟨by decide, by decide, by decide⟩

/-- Properties of a printed `FixtureParam` name needed for round-trip parsing. -/
private structure FixtureParamNameOk (p : FixtureParam) : Prop where
  /-- Lookup by name recovers `p`. -/
  ofName?_eq : FixtureParam.ofName? p.name.toList = some p
  /-- Every fixture subparameter name contains `_`, distinguishing it from numeric table rows. -/
  mem_underscore : '_' ∈ p.name.toList
  /-- The name is a valid printable word. -/
  word_ok : wordOk p.name.toList = true

private theorem fixtureParamNameOk (p : FixtureParam) : FixtureParamNameOk p := by
  cases p <;> exact ⟨by decide, by decide, by decide⟩

private theorem ofName?_printValue (q : ℚ) : FixtureParam.ofName? (printValue q) = none := by
  unfold FixtureParam.ofName?
  rw [List.find?_eq_none]
  intro p _ hp
  exact not_mem_printValue (c := '_') (by decide) (by decide) (by decide) q
    (beq_iff_eq.1 hp ▸ (fixtureParamNameOk p).mem_underscore)

private theorem table_print {k : Kw} {t : List TableRow} (h : t.all rowOk = true) :
    table (tableBlock k t) = .ok t := by
  have hm := Except.mapM_eq_ok_map (g := fun r => r) (f := tableRow ∘ rowWords)
    fun r hr => tableRow_rowWords (List.all_eq_true.1 h r hr)
  simp [table, tableBlock, noArgs, hm]

private theorem table_option_print {k : Kw} {o : Option (List TableRow)}
    (ho : o.all (·.all rowOk) = true) :
    (o.map (tableBlock k)).mapM table = .ok o := by
  simpa using optionMapM_map (h := id) (g := tableBlock k) (f := table) (o := o)
    fun t ht => table_print (by simpa using (Option.all_eq_true _ _).1 ho _ ht)

private theorem dropEq_slopeWords (s : SlopeCorners) : dropEq (slopeWords s) = slopeWords s :=
  dropEq_cons (printSlope_ne_eq _) _

private theorem ramp_print {r : Ramp} (h : rampOk r = true) :
    ramp ⟨.ramp, [], rampRows r⟩ = .ok r := by
  rcases r with ⟨_ | a, _ | b, _ | c⟩ <;>
    simp only [rampOk, Bool.and_eq_true, Option.all_some, Option.all_none, Bool.true_and,
      Bool.and_true] at h <;>
    simp +decide [ramp, noArgs, rampRows, optRow, rowNotes, rowNote, rowArgs, dropEq_slopeWords,
      dropEq_cons (printValue_ne_eq _), single, *, slopeCorners_slopeWords, val_printValue]

private theorem append_takeWhile {α : Type} {p : α → Bool} {l₁ l₂ : List α}
    (h₁ : ∀ a ∈ l₁, p a = true) (h₂ : ∀ a ∈ l₂, p a = false) :
    (l₁ ++ l₂).takeWhile p = l₁ ∧ (l₁ ++ l₂).dropWhile p = l₂ := by
  rw [List.takeWhile_append_of_pos h₁, List.dropWhile_append_of_pos h₁]
  cases l₂ with
  | nil => simp
  | cons a l => simp [h₂ a List.mem_cons_self]

private theorem waveformOf_print {w : Waveform} (h : waveformOk w = true) :
    waveformOf (waveformBlock w) = .ok (some w) := by
  rcases w with ⟨rising, fs, tb⟩
  simp only [waveformOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hf, hv⟩, ht⟩ := h
  -- Classify fixture rows versus numeric table rows so `takeWhile`/`dropWhile` splits cleanly.
  have h₁ : ∀ r ∈ fs.map fixtureWords, isFixtureRow r = true := by
    simp [isFixtureRow, fixtureWords, (fixtureParamNameOk _).ofName?_eq]
  have h₂ : ∀ r ∈ tb.map rowWords, isFixtureRow r = false := by
    simp [isFixtureRow, rowWords, ofName?_printValue]
  obtain ⟨htw, hdw⟩ := append_takeWhile h₁ h₂
  -- Parse the fixture rows and table rows back independently.
  have hfm : (fs.map fixtureWords).mapM fixtureRow = .ok (fs.map fun f => f) := by
    rw [List.mapM_map]
    exact Except.mapM_eq_ok_map fun f hf' => by
      simp [fixtureRow, fixtureWords, (fixtureParamNameOk _).ofName?_eq,
        dropEq_cons (printValue_ne_eq _), single, val_printValue (hv f hf')]
  have htm : (tb.map rowWords).mapM tableRow = .ok (tb.map fun r => r) := by
    rw [List.mapM_map]
    exact Except.mapM_eq_ok_map fun r hr => tableRow_rowWords (ht r hr)
  have hw : ∀ k, waveform rising ⟨k, [], fs.map fixtureWords ++ tb.map rowWords⟩ =
      .ok ⟨rising, fs, tb⟩ := by
    intro k
    simp only [waveform, noArgs, List.isEmpty_nil, ↓reduceIte, htw, hdw]
    simp only [List.map_id'] at hfm htm
    simp [hfm, htm, hf]
  cases rising <;> simp [waveformOf, hw, waveformBlock]

private theorem once_of_filter {k : Kw} {bs : List Block} {o : Option Block}
    (h : bs.filter (·.kw == k) = o.toList) : once k bs = .ok o := by
  unfold once
  rw [h]
  cases o <;> rfl

private theorem filter_seg {α : Type} (f : α → Block) {k' : Kw} (hf : ∀ a, (f a).kw = k')
    (k : Kw) (o : Option α) :
    (o.map f).toList.filter (·.kw == k) = if k' = k then (o.map f).toList else [] := by
  cases o with
  | none => simp
  | some a => by_cases hk : k' = k <;> simp [hf, hk]

section ModelRoundTrip

variable {m : Model}

private theorem modelSubs_filter {k : Kw} (hr : k ≠ .risingWaveform) (hf : k ≠ .fallingWaveform) :
    (m.waveforms.map waveformBlock).filter (·.kw == k) = [] := by
  rw [List.filter_eq_nil_iff]
  intro b hb
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hb
  rcases waveformBlock_kw w with h | h <;> rw [h] <;> simp [Ne.symm hr, Ne.symm hf]

private theorem modelTables_waveformOf : ∀ b ∈ modelTables m, waveformOf b = .ok none := by
  intro b hb
  simp only [modelTables, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hb
  rcases hb with (((((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) |
    ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) <;> rfl

private theorem waveforms_print (h : m.waveforms.all waveformOk = true) :
    (modelSubs m).mapM waveformOf =
      .ok ((modelTables m).map (fun _ => none) ++ m.waveforms.map some) := by
  have h₁ := Except.mapM_eq_ok_map (g := fun _ => (none : Option Waveform))
    (modelTables_waveformOf (m := m))
  have h₂ : (m.waveforms.map waveformBlock).mapM waveformOf = .ok (m.waveforms.map some) := by
    rw [List.mapM_map]
    exact Except.mapM_eq_ok_map fun w hw => waveformOf_print (List.all_eq_true.1 h w hw)
  rw [modelSubs, List.mapM_append, h₁, h₂]
  rfl

private theorem checkBlocks_modelSubs :
    checkBlocks (modelSubs m) (fun k => k.isModelData || k.isModelNote || k.isText)
      "in a [Model]" = .ok () := by
  rw [checkBlocks, List.find?_eq_none.2 fun b hb => by simp [modelSubs_kw hb]]

private theorem blockNotes_modelSubs :
    blockNotes (modelSubs m) (fun k => k.isModelNote || k.isText) = [] := by
  simp only [blockNotes, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro b hb
  have h := modelSubs_kw hb
  revert h
  cases b.kw <;> decide

private theorem filter_modelSubs {k : Kw} (hr : k ≠ .risingWaveform) (hf : k ≠ .fallingWaveform) :
    (modelSubs m).filter (·.kw == k) =
      (if Kw.voltageRange = k then (m.voltageRange.map fun c =>
          (⟨.voltageRange, cornersWords c, []⟩ : Block)).toList else []) ++
      (if Kw.pulldown = k then (m.pulldown.map (tableBlock .pulldown)).toList else []) ++
      (if Kw.pullup = k then (m.pullup.map (tableBlock .pullup)).toList else []) ++
      (if Kw.gndClamp = k then (m.gndClamp.map (tableBlock .gndClamp)).toList else []) ++
      (if Kw.powerClamp = k then (m.powerClamp.map (tableBlock .powerClamp)).toList else []) ++
      (if Kw.ramp = k then (m.ramp.map fun r => (⟨.ramp, [], rampRows r⟩ : Block)).toList
        else []) := by
  rw [modelSubs, modelTables, List.filter_append, modelSubs_filter hr hf, List.append_nil]
  simp only [List.filter_append]
  rw [filter_seg (fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block)) (fun _ => rfl),
    filter_seg (tableBlock .pulldown) (fun _ => rfl),
    filter_seg (tableBlock .pullup) (fun _ => rfl),
    filter_seg (tableBlock .gndClamp) (fun _ => rfl),
    filter_seg (tableBlock .powerClamp) (fun _ => rfl),
    filter_seg (fun r => (⟨.ramp, [], rampRows r⟩ : Block)) (fun _ => rfl)]

private theorem readSection_model (h : m.isPrintable = true) :
    readSection (modelHead m, modelSubs m) = .ok (.model m, []) := by
  simp only [Model.isPrintable, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hc⟩, hvr⟩, hpd⟩, hpu⟩, hgc⟩, hpc⟩, hrp⟩, hwf⟩ := h
  -- Locate each single-occurrence optional sub-block inside `modelSubs m`.
  have hvr' : once .voltageRange (modelSubs m) =
      .ok (m.voltageRange.map fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block)) :=
    once_of_filter ((filter_modelSubs (by decide) (by decide)).trans (by simp))
  have hpd' : once .pulldown (modelSubs m) = .ok (m.pulldown.map (tableBlock .pulldown)) :=
    once_of_filter ((filter_modelSubs (by decide) (by decide)).trans (by simp))
  have hpu' : once .pullup (modelSubs m) = .ok (m.pullup.map (tableBlock .pullup)) :=
    once_of_filter ((filter_modelSubs (by decide) (by decide)).trans (by simp))
  have hgc' : once .gndClamp (modelSubs m) = .ok (m.gndClamp.map (tableBlock .gndClamp)) :=
    once_of_filter ((filter_modelSubs (by decide) (by decide)).trans (by simp))
  have hpc' : once .powerClamp (modelSubs m) = .ok (m.powerClamp.map (tableBlock .powerClamp)) :=
    once_of_filter ((filter_modelSubs (by decide) (by decide)).trans (by simp))
  have hrp' : once .ramp (modelSubs m) =
      .ok (m.ramp.map fun r => (⟨.ramp, [], rampRows r⟩ : Block)) :=
    once_of_filter ((filter_modelSubs (by decide) (by decide)).trans (by simp))
  -- Read back optional `[Voltage Range]` and `[Ramp]` blocks.
  have hvr'' : (m.voltageRange.map fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block)).mapM
      voltageRange = .ok m.voltageRange := by
    simpa using optionMapM_map (h := id) (o := m.voltageRange) (f := voltageRange)
      (g := fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block))
      fun c hc' => by
        simp [voltageRange, corners_cornersWords ((Option.all_eq_true _ _).1 hvr _ hc')]
  have hrp'' : (m.ramp.map fun r => (⟨.ramp, [], rampRows r⟩ : Block)).mapM ramp = .ok m.ramp := by
    simpa using optionMapM_map (h := id) (o := m.ramp) (f := ramp)
      (g := fun r => (⟨.ramp, [], rampRows r⟩ : Block))
      fun r hr' => ramp_print ((Option.all_eq_true _ _).1 hrp _ hr')
  -- Combine all parsed sub-blocks and check that zero notes are emitted.
  have hmt := modelTypeNameOk m.modelType
  simp +decide [readSection, modelHead, readModel, checkBlocks_modelSubs, rowNotes, rowNote,
    needRow, rowArgs, hvr', hpd', hpu', hgc', hpc', hrp', hvr'', hrp'',
    table_option_print hpd, table_option_print hpu, table_option_print hgc,
    table_option_print hpc, waveforms_print hwf, blockNotes_modelSubs, dropEq_cornersWords,
    corners_cornersWords hc, dropEq_cons hmt.ne_eq, hmt.ofName?_eq, modelIgnoredRows,
    List.reduceOption]

end ModelRoundTrip

/-! ### The round trip -/

private theorem good_cornersWords {c : Corners} (h : cornersOk c = true) :
    ∀ w ∈ cornersWords c, Good w := by
  simp only [cornersOk, Bool.and_eq_true] at h
  obtain ⟨⟨htyp, hmin⟩, hmax⟩ := h
  simp only [cornersWords, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl)
  · exact good_printValue htyp
  · exact good_printCell hmin
  · exact good_printCell hmax

private theorem good_rowWords {r : TableRow} (h : rowOk r = true) : ∀ w ∈ rowWords r, Good w := by
  simp only [rowOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx, htyp⟩, hmin⟩, hmax⟩ := h
  simp only [rowWords, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl | rfl)
  · exact good_printValue hx
  · exact good_printCell htyp
  · exact good_printCell hmin
  · exact good_printCell hmax

private theorem good_slopeWords {s : SlopeCorners} (h : slopeCornersOk s = true) :
    ∀ w ∈ slopeWords s, Good w := by
  simp only [slopeCornersOk, Bool.and_eq_true] at h
  obtain ⟨⟨htyp, hmin⟩, hmax⟩ := h
  simp only [slopeWords, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl)
  · exact good_printSlope htyp
  · exact good_printSlopeCell hmin
  · exact good_printSlopeCell hmax

private theorem rowWordsOk_cons {n : String} (hn : wordOk n.toList = true) {ws : List (List Char)}
    (h : ∀ w ∈ ws, Good w) : RowWordsOk (n.toList :: ws) :=
  ⟨List.cons_ne_nil _ _, fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact good_of_wordOk hn
    · exact h w hw⟩

private theorem rowWordsOk_optRow {α : Type} {n : String} (hn : wordOk n.toList = true)
    {f : α → List (List Char)} {o : Option α} (hf : ∀ a, o = some a → ∀ w ∈ f a, Good w)
    {row : List (List Char)} (h : row ∈ optRow n f o) : RowWordsOk row := by
  cases o with
  | none => simp [optRow] at h
  | some a =>
    simp only [optRow, List.mem_singleton] at h
    exact h ▸ rowWordsOk_cons hn (hf a rfl)

private theorem rowWordsOk_pinWords {p : Pin} (h : pinOk p = true) : RowWordsOk (pinWords p) := by
  simp only [pinOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, hs⟩, hm⟩, hpkg⟩ := h
  refine ⟨by simp [pinWords], fun w hw => ?_⟩
  simp only [pinWords, List.cons_append, List.mem_cons, List.nil_append] at hw
  rcases hw with rfl | rfl | rfl | hw
  · exact good_of_wordOk hn
  · exact good_of_wordOk hs
  · exact good_of_wordOk hm
  · rcases hpp : p.package with _ | ⟨r, l, c⟩
    · simp [hpp] at hw
    · simp only [hpp, Option.all_some, Bool.and_eq_true] at hw hpkg
      obtain ⟨⟨hr, hl⟩, hc⟩ := hpkg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact good_printCell hr
      · exact good_printCell hl
      · exact good_printCell hc

private theorem blockOk_table {k : Kw} {t : List TableRow} (h : t.all rowOk = true) :
    BlockOk (tableBlock k t) := by
  refine ⟨by simp [tableBlock], fun r hr => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  exact ⟨by simp [rowWords], good_rowWords (List.all_eq_true.1 h x hx)⟩

private theorem blockOk_ramp {r : Ramp} (h : rampOk r = true) :
    BlockOk ⟨.ramp, [], rampRows r⟩ := by
  simp only [rampOk, Bool.and_eq_true] at h
  obtain ⟨⟨hrise, hfall⟩, hrLoad⟩ := h
  refine ⟨by simp, fun row hrow => ?_⟩
  simp only [rampRows, List.mem_append] at hrow
  rcases hrow with (hrow | hrow) | hrow
  · exact rowWordsOk_optRow (by decide)
      (fun s hs => good_slopeWords (by simpa [hs] using hrise)) hrow
  · exact rowWordsOk_optRow (by decide)
      (fun s hs => good_slopeWords (by simpa [hs] using hfall)) hrow
  · refine rowWordsOk_optRow (by decide) (fun q hq v hv => ?_) hrow
    simp only [List.mem_singleton] at hv
    subst hv
    exact good_printValue (by simpa [hq] using hrLoad)

private theorem blockOk_waveform {w : Waveform} (h : waveformOk w = true) :
    BlockOk (waveformBlock w) := by
  simp only [waveformOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨-, hvals⟩, htbl⟩ := h
  refine ⟨by simp [waveformBlock], fun row hrow => ?_⟩
  simp only [waveformBlock, List.mem_append, List.mem_map] at hrow
  rcases hrow with ⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩
  · refine ⟨by simp [fixtureWords], fun v hv => ?_⟩
    simp only [fixtureWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact good_of_wordOk (fixtureParamNameOk f.param).word_ok
    · exact good_printValue (hvals f hf)
  · exact ⟨by simp [rowWords], good_rowWords (htbl x hx)⟩

private theorem blockOk_componentBlocks {c : Component}
    (h : (Section.component c).isPrintable = true) :
    ∀ b ∈ sectionBlocks (.component c), BlockOk b := by
  simp only [Section.isPrintable, Component.isPrintable, Bool.and_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn, hr⟩, hl⟩, hc⟩, hp⟩ := h
  simp only [sectionBlocks, sectionHead, sectionSubs, componentHead, componentSubs,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro b (rfl | rfl | rfl)
  · -- `[Component]` header block
    exact ⟨fun a ha => good_of_wordOk (hn a ha), by simp⟩
  · -- `[Package]` block with `R_pkg`, `L_pkg`, and `C_pkg` rows
    refine ⟨by simp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl)
    · exact rowWordsOk_cons (by decide) (good_cornersWords hr)
    · exact rowWordsOk_cons (by decide) (good_cornersWords hl)
    · exact rowWordsOk_cons (by decide) (good_cornersWords hc)
  · -- `[Pin]` block with column header and pin rows
    have hph : pinHeader.all wordOk = true := by decide
    refine ⟨fun a ha => good_of_wordOk (List.all_eq_true.1 hph a ha), fun r hr => ?_⟩
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hr
    exact rowWordsOk_pinWords (hp p hp')

private theorem blockOk_modelBlocks {m : Model} (h : (Section.model m).isPrintable = true) :
    ∀ b ∈ sectionBlocks (.model m), BlockOk b := by
  simp only [Section.isPrintable, Model.isPrintable, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hc⟩, hvr⟩, hpd⟩, hpu⟩, hgc⟩, hpc⟩, hrp⟩, hwf⟩ := h
  intro b hb
  simp only [sectionBlocks, sectionHead, sectionSubs, List.mem_cons] at hb
  rcases hb with rfl | hb
  · -- `[Model]` header block with `Model_type` and `C_comp` rows
    refine ⟨fun a ha => ?_, ?_⟩
    · simp only [modelHead, List.mem_singleton] at ha
      subst ha
      exact good_of_wordOk hn
    simp only [modelHead, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · refine rowWordsOk_cons (by decide) fun w hw => ?_
      simp only [List.mem_singleton] at hw
      subst hw
      exact good_of_wordOk (modelTypeNameOk m.modelType).word_ok
    · exact rowWordsOk_cons (by decide) (good_cornersWords hc)
  -- Optional sub-blocks: `[Voltage Range]`, I-V tables, `[Ramp]`, and waveforms
  simp only [modelSubs, modelTables, List.mem_append, Option.mem_toList,
    Option.map_eq_some_iff, List.mem_map] at hb
  rcases hb with (((((⟨c, hc', rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) |
    ⟨t, ht, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨w, hw, rfl⟩
  · exact ⟨good_cornersWords (by simpa [hc'] using hvr), by simp⟩
  · exact blockOk_table (by simpa [ht] using hpd)
  · exact blockOk_table (by simpa [ht] using hpu)
  · exact blockOk_table (by simpa [ht] using hgc)
  · exact blockOk_table (by simpa [ht] using hpc)
  · exact blockOk_ramp (by simpa [hr] using hrp)
  · exact blockOk_waveform (List.all_eq_true.1 hwf w hw)

private theorem blockOk_sectionBlocks {s : Section} (h : s.isPrintable = true) :
    ∀ b ∈ sectionBlocks s, BlockOk b := by
  cases s with
  | component c => exact blockOk_componentBlocks h
  | model m => exact blockOk_modelBlocks h

private theorem sectionBlocks_ne_end {s : Section} {b : Block} (hb : b ∈ sectionBlocks s) :
    b.kw ≠ .end_ := by
  rcases List.mem_cons.1 hb with rfl | hb
  · cases s <;> simp [sectionHead, componentHead, modelHead]
  · exact (sectionSubs_kw s b hb).ne_end

private theorem lineOk_flatMap_blockLines {bs : List Block} (hbs : ∀ b ∈ bs, BlockOk b)
    {l : List Char} (hl : l ∈ bs.flatMap blockLines) : LineOk l := by
  obtain ⟨b, hb, hl⟩ := List.mem_flatMap.1 hl
  exact lineOk_blockLines (hbs b hb) l hl

private theorem all_isAsciiChar_joinLines {ls : List (List Char)} (hls : ∀ l ∈ ls, LineOk l) :
    (ls.flatMap (· ++ ['\n'])).all isAsciiChar = true := by
  rw [List.all_eq_true]
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatMap.1 hc
  rcases List.mem_append.1 hc with hc | hc
  · exact (hls l hl).ascii c hc
  · simp only [List.mem_singleton] at hc
    subst hc
    rfl

private theorem lines_joinLines {ls : List (List Char)} (hls : ∀ l ∈ ls, LineOk l) :
    lines (ls.flatMap (· ++ ['\n'])) = ls ++ [[]] := by
  have h := lines_flatMap [] (ls := ls)
    fun l hl c hc => beq_eq_false_iff_ne.2 ((hls l hl).ne_newline c hc)
  rw [List.append_nil] at h
  exact h

section FileRoundTrip

variable {F : IbisFile}

private theorem blockOk_toBlocks (h : F.isPrintable = true) :
    ∀ b ∈ toBlocks F, BlockOk b := by
  simp only [IbisFile.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  intro b hb
  simp only [toBlocks, List.mem_cons, List.mem_append, List.mem_flatMap] at hb
  rcases hb with rfl | ⟨s, hs, hb⟩ | rfl | hb
  · refine ⟨fun a ha => ?_, by simp⟩
    simp only [List.mem_singleton] at ha
    subst ha
    have hv : versions.all wordOk = true := by decide
    exact good_of_wordOk (List.all_eq_true.1 hv _ (List.contains_iff_mem.1 h.1))
  · exact blockOk_sectionBlocks (h.2 s hs) b hb
  · exact ⟨by simp, by simp⟩
  · exact absurd hb List.not_mem_nil

private theorem readBlocks_toBlocks (h : F.isPrintable = true) :
    readBlocks (toBlocks F) = .ok ⟨F, []⟩ := by
  simp only [IbisFile.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  -- No emitted section block carries `[End]`, so `untilEnd` stops at the final marker.
  have hend : ∀ b ∈ F.sections.flatMap sectionBlocks, b.kw ≠ .end_ := fun _ hb =>
    let ⟨_, _, hb⟩ := List.mem_flatMap.1 hb
    sectionBlocks_ne_end hb
  -- Every section reads back with no notes.
  have hsec : (F.sections.map fun s => (sectionHead s, sectionSubs s)).mapM readSection =
      .ok (F.sections.map fun s => ((s, []) : Section × List String)) := by
    rw [List.mapM_map]
    refine Except.mapM_eq_ok_map fun s hs => ?_
    cases s with
    | component c => exact readSection_component (h.2 _ hs)
    | model m => exact readSection_model (h.2 _ hs)
  simp only [readBlocks, toBlocks, h.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    untilEnd_append hend, Except.ok_bind]
  rw [sectionize_sections]
  simp [checkBlocks, blockNotes, hsec, Function.comp_def]

/-- **The round trip**: the reader reads back the printed text of every printable file, with no
notes. -/
theorem parse_print (h : F.isPrintable = true) : parse (print F) = .ok ⟨F, []⟩ := by
  -- Establish block and line invariants for the emitted text.
  have hbs := blockOk_toBlocks h
  have hls : ∀ l ∈ (toBlocks F).flatMap blockLines, LineOk l :=
    fun _ hl => lineOk_flatMap_blockLines hbs hl
  -- Invert `lines`, `lex`, `group`, and `readBlocks` in sequence.
  rw [parse, print, String.toList_ofList]
  simp only [all_isAsciiChar_joinLines hls, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    lines_joinLines hls, lex_blocks hbs]
  simp [group_blocks, readBlocks_toBlocks h]

end FileRoundTrip

end RoundTrip

end Cslib.Electrical.Ibis
