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

## Main definitions

* `Cslib.Electrical.Ibis.print`, `Cslib.Electrical.Ibis.IbisFile.isPrintable`.

## Main statements

* `Cslib.Electrical.Ibis.parse_print`: the round trip.
-/

@[expose] public section

namespace Cslib.Electrical.Ibis

open Cslib.Electrical.Text (printValue isDecimal)

/-! ### The printer -/

/-- The text of an entry: `NA` or the value. -/
def printCell : Option ℚ → List Char
  | none => "NA".toList
  | some q => printValue q

/-- The text of a ramp rate, `dv/dt`. -/
def printSlope (s : Slope) : List Char := printValue s.dv ++ '/' :: printValue s.dt

/-- The text of a ramp rate or `NA`. -/
def printSlopeCell : Option Slope → List Char
  | none => "NA".toList
  | some s => printSlope s

/-- The words `typ min max`. -/
def cornersWords (c : Corners) : List (List Char) :=
  [printValue c.typ, printCell c.min, printCell c.max]

/-- The words of a table row. -/
def rowWords (r : TableRow) : List (List Char) :=
  [printValue r.x, printCell r.typ, printCell r.min, printCell r.max]

/-- The words of ramp rates `typ min max`. -/
def slopeWords (s : SlopeCorners) : List (List Char) :=
  [printSlope s.typ, printSlopeCell s.min, printSlopeCell s.max]

/-- The row named `n` with the words `f a`, if `a` is present. -/
def optRow {α : Type} (n : String) (f : α → List (List Char)) : Option α → List (List (List Char))
  | none => []
  | some a => [n.toList :: f a]

/-- The rows of `[Ramp]`. -/
def rampRows (r : Ramp) : List (List (List Char)) :=
  optRow "dV/dt_r" slopeWords r.rise ++ optRow "dV/dt_f" slopeWords r.fall ++
    optRow "R_load" (fun q => [printValue q]) r.rLoad

/-- The words of a fixture row. -/
def fixtureWords (f : FixtureValue) : List (List Char) := [f.param.name.toList, printValue f.value]

/-- The block of a waveform. -/
def waveformBlock (w : Waveform) : Block :=
  ⟨if w.rising then .risingWaveform else .fallingWaveform, [],
    w.fixture.map fixtureWords ++ w.table.map rowWords⟩

/-- The block of a table. -/
def tableBlock (k : Kw) (t : List TableRow) : Block := ⟨k, [], t.map rowWords⟩

/-- The first block of a model: `[Model] name` with the rows `Model_type` and `C_comp`. -/
def modelHead (m : Model) : Block :=
  ⟨.model, [m.name], [["Model_type".toList, m.modelType.name.toList],
    "C_comp".toList :: cornersWords m.cComp]⟩

/-- The blocks of a model's keywords other than its waveforms. -/
def modelTables (m : Model) : List Block :=
  (m.voltageRange.map fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block)).toList ++
    (m.pulldown.map (tableBlock .pulldown)).toList ++ (m.pullup.map (tableBlock .pullup)).toList ++
    (m.gndClamp.map (tableBlock .gndClamp)).toList ++
    (m.powerClamp.map (tableBlock .powerClamp)).toList ++
    (m.ramp.map fun r => (⟨.ramp, [], rampRows r⟩ : Block)).toList

/-- The other blocks of a model. -/
def modelSubs (m : Model) : List Block := modelTables m ++ m.waveforms.map waveformBlock

/-- The words of a pin row. -/
def pinWords (p : Pin) : List (List Char) :=
  [p.name, p.signal, p.model] ++ match p.package with
    | none => []
    | some pp => [printCell pp.r, printCell pp.l, printCell pp.c]

/-- The columns of `[Pin]`, as printed. -/
def pinHeader : List (List Char) :=
  ["signal_name".toList, "model_name".toList, "R_pin".toList, "L_pin".toList, "C_pin".toList]

/-- The words of a component name. -/
def nameWords (n : List Char) : List (List Char) := Text.splitBy (· == ' ') n

/-- The first block of a component, `[Component] name`. -/
def componentHead (c : Component) : Block := ⟨.component, nameWords c.name, []⟩

/-- The other blocks of a component: `[Package]` and `[Pin]`. -/
def componentSubs (c : Component) : List Block :=
  [⟨.package, [], ["R_pkg".toList :: cornersWords c.package.r,
      "L_pkg".toList :: cornersWords c.package.l, "C_pkg".toList :: cornersWords c.package.c]⟩,
    ⟨.pin, pinHeader, c.pins.map pinWords⟩]

/-- The first block of a section. -/
def sectionHead : Section → Block
  | .component c => componentHead c
  | .model m => modelHead m

/-- The other blocks of a section. -/
def sectionSubs : Section → List Block
  | .component c => componentSubs c
  | .model m => modelSubs m

/-- The blocks of a section. -/
def sectionBlocks (s : Section) : List Block := sectionHead s :: sectionSubs s

/-- The blocks of a file. -/
def toBlocks (F : IbisFile) : List Block :=
  ⟨.ibisVer, [F.version], []⟩ :: (F.sections.flatMap sectionBlocks ++ [⟨.end_, [], []⟩])

/-- The lines of a block: the keyword with its arguments, then its rows, indented. -/
def blockLines (b : Block) : List (List Char) :=
  ('[' :: b.kw.name.toList ++ ']' :: ' ' :: [' '].intercalate b.args) ::
    b.rows.map fun r => ' ' :: [' '].intercalate r

/-- **The printer.** -/
def print (F : IbisFile) : String :=
  String.ofList (((toBlocks F).flatMap blockLines).flatMap (· ++ ['\n']))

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

open Cslib.Electrical.Text (IsWord words_line newline_not_mem_line printValue_chars
  isWord_printValue lines_flatMap splitBy_eq_splitOnP isBlank words lines splitBy)

/-- A character that is not a digit, `-` or `e` does not occur in a printed value. -/
private theorem not_mem_printValue {c : Char} (h : c.isDigit = false ∧ c ≠ '-' ∧ c ≠ 'e')
    (q : ℚ) : c ∉ printValue q := fun hc => by
  rcases printValue_chars c hc with h' | h' | h'
  · exact absurd h' (by simp [h.1])
  · exact h.2.1 h'
  · exact h.2.2 h'

private theorem isNumChar_printValue (q : ℚ) : ∀ c ∈ printValue q, isNumChar c = true := by
  intro c hc
  rcases printValue_chars c hc with h | rfl | rfl
  · simp [isNumChar, h]
  · rfl
  · rfl

/-- **Values are read back.** -/
theorem value?_printValue {q : ℚ} (hq : isDecimal q = true) : value? (printValue q) = some q := by
  have h1 : (printValue q).takeWhile isNumChar = printValue q :=
    List.takeWhile_eq_self_iff.2 (isNumChar_printValue q)
  have h2 : (printValue q).dropWhile isNumChar = [] :=
    List.dropWhile_eq_nil_iff.2 (isNumChar_printValue q)
  simp [value?, h1, h2, Text.value?_printValue hq, unitScale?]

private theorem val_printValue {q : ℚ} (hq : isDecimal q = true) : val (printValue q) = .ok q := by
  simp [val, value?_printValue hq]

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
  isNA_of (not_mem_printValue (by decide) q) (not_mem_printValue (by decide) q)

private theorem cell_printCell {o : Option ℚ} (h : cellOk o = true) :
    cell (printCell o) = .ok o := by
  cases o with
  | none => rfl
  | some q => simp [cell, printCell, isNA_printValue, val_printValue (by simpa [cellOk] using h)]

private theorem not_mem_printSlope {c : Char} (h : c.isDigit = false ∧ c ≠ '-' ∧ c ≠ 'e')
    (h' : c ≠ '/') (s : Slope) : c ∉ printSlope s := by
  simp only [printSlope, List.mem_append, List.mem_cons, not_or]
  exact ⟨not_mem_printValue h _, h', not_mem_printValue h _⟩

private theorem slope_printSlope {s : Slope} (h : slopeOk s = true) :
    slope (printSlope s) = .ok s := by
  simp only [slopeOk, Bool.and_eq_true] at h
  have hsep : ∀ x ∈ printValue s.dv, (x == '/') = false := fun x hx => by
    have := not_mem_printValue (c := '/') (by decide) s.dv
    exact beq_eq_false_iff_ne.2 fun h' => this (h' ▸ hx)
  have hsep' : ∀ x ∈ printValue s.dt, (x == '/') = false := fun x hx => by
    have := not_mem_printValue (c := '/') (by decide) s.dt
    exact beq_eq_false_iff_ne.2 fun h' => this (h' ▸ hx)
  have hs : splitBy (· == '/') (printSlope s) = [printValue s.dv, printValue s.dt] := by
    rw [splitBy_eq_splitOnP, printSlope,
      List.splitOnP_append_cons_of_forall_mem hsep _ (by decide)]
    simpa using List.splitOnP_eq_singleton hsep'
  simp [slope, hs, val_printValue h.1, val_printValue h.2]

private theorem slopeCell_printSlopeCell {o : Option Slope} (h : o.all slopeOk = true) :
    slopeCell (printSlopeCell o) = .ok o := by
  cases o with
  | none => rfl
  | some s =>
    have hna : isNA (printSlope s) = false :=
      isNA_of (not_mem_printSlope (by decide) (by decide) s)
        (not_mem_printSlope (by decide) (by decide) s)
    simp [slopeCell, printSlopeCell, hna, slope_printSlope (by simpa using h)]

private theorem corners_cornersWords {c : Corners} (h : cornersOk c = true) :
    corners (cornersWords c) = .ok c := by
  simp only [cornersOk, Bool.and_eq_true] at h
  simp [corners, cornersWords, val_printValue h.1.1, cell_printCell h.1.2, cell_printCell h.2]

private theorem tableRow_rowWords {r : TableRow} (h : rowOk r = true) :
    tableRow (rowWords r) = .ok r := by
  simp only [rowOk, Bool.and_eq_true] at h
  simp [tableRow, rowWords, val_printValue h.1.1.1, cell_printCell h.1.1.2, cell_printCell h.1.2,
    cell_printCell h.2]

private theorem slopeCorners_slopeWords {s : SlopeCorners} (h : slopeCornersOk s = true) :
    slopeCorners (slopeWords s) = .ok s := by
  simp only [slopeCornersOk, Bool.and_eq_true] at h
  simp [slopeCorners, slopeWords, slope_printSlope h.1.1, slopeCell_printSlopeCell h.1.2,
    slopeCell_printSlopeCell h.2]

private theorem dropEq_cons {w : List Char} (h : w ≠ ['=']) (ws : List (List Char)) :
    dropEq (w :: ws) = w :: ws := by
  simp [dropEq, h]

private theorem printValue_ne_eq (q : ℚ) : printValue q ≠ ['='] := fun h =>
  not_mem_printValue (c := '=') (by decide) q (h ▸ List.mem_singleton_self _)

private theorem printSlope_ne_eq (s : Slope) : printSlope s ≠ ['='] := fun h =>
  not_mem_printSlope (c := '=') (by decide) (by decide) s (h ▸ List.mem_singleton_self _)

/-- `List.mapM` over a mapped list whose steps succeed. -/
private theorem mapM_map_eq_ok {α β γ : Type} {f : β → Except String γ} {g : α → β}
    {h : α → γ} : ∀ {l : List α}, (∀ a ∈ l, f (g a) = .ok (h a)) →
      (l.map g).mapM f = .ok (l.map h)
  | [], _ => rfl
  | a :: l, hf => by
    simp [hf a List.mem_cons_self, mapM_map_eq_ok fun b hb => hf b (List.mem_cons_of_mem _ hb)]

private theorem mapM_comp_eq_ok {α β γ : Type} {f : β → Except String γ} {g : α → β}
    {h : α → γ} {l : List α} (hf : ∀ a ∈ l, f (g a) = .ok (h a)) :
    l.mapM (f ∘ g) = .ok (l.map h) :=
  Except.mapM_eq_ok_map hf

private theorem optionMapM_map {α β γ : Type} {f : β → Except String γ} {g : α → β}
    {h : α → γ} {o : Option α} (hf : ∀ a ∈ o, f (g a) = .ok (h a)) :
    (o.map g).mapM f = .ok (o.map h) := by
  cases o with
  | none => rfl
  | some a => simp [hf a rfl]

/-! ### Lines and words -/

/-- A word that the printer writes and the reader reads back. -/
private def Good (w : List Char) : Prop :=
  w ≠ [] ∧ ∀ c ∈ w, isAsciiChar c = true ∧ isBlank c = false ∧ c ≠ '\n' ∧ c ≠ '|'

private theorem good_of_wordOk {w : List Char} (h : wordOk w = true) : Good w := by
  simp only [wordOk, Bool.and_eq_true, List.isEmpty_eq_false_iff,
    List.all_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact ⟨h.1, fun c hc => ⟨(h.2 c hc).1.1.1, (h.2 c hc).1.1.2, (h.2 c hc).1.2, (h.2 c hc).2⟩⟩

private theorem isWord_of_good {w : List Char} (h : Good w) : IsWord w :=
  ⟨h.1, fun c hc => ⟨(h.2 c hc).2.1, (h.2 c hc).2.2.1⟩⟩

private theorem good_lit {w : List Char} (h : wordOk w = true) : Good w := good_of_wordOk h

private theorem digit_ascii {c : Char} (h : c.isDigit = true) :
    isAsciiChar c = true ∧ isBlank c = false ∧ c ≠ '\n' ∧ c ≠ '|' := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (48 : UInt32) ≤ c.val := h.1
  have h2 : c.val ≤ (57 : UInt32) := h.2
  have h1' : 48 ≤ c.val.toNat := h1
  have h2' : c.val.toNat ≤ 57 := h2
  have e : c.toNat = c.val.toNat := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [isAsciiChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left; left
    exact ⟨show (32 : UInt32).toNat ≤ c.val.toNat by simp; omega,
      show c.val.toNat ≤ (126 : UInt32).toNat by simp; omega⟩
  · simp only [isBlank, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rintro rfl <;> simp at h1'
  · rintro rfl; simp at h1'
  · rintro rfl; simp at h2'

private theorem good_printValue {q : ℚ} (hq : isDecimal q = true) : Good (printValue q) := by
  refine ⟨(isWord_printValue hq).1, fun c hc => ?_⟩
  rcases printValue_chars c hc with h | rfl | rfl
  · exact digit_ascii h
  · decide
  · decide

private theorem good_printCell {o : Option ℚ} (h : cellOk o = true) : Good (printCell o) := by
  cases o with
  | none => exact good_lit (by decide)
  | some q => exact good_printValue (by simpa [cellOk] using h)

private theorem good_printSlope {s : Slope} (h : slopeOk s = true) : Good (printSlope s) := by
  simp only [slopeOk, Bool.and_eq_true] at h
  refine ⟨by simp [printSlope], fun c hc => ?_⟩
  simp only [printSlope, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc
  · exact (good_printValue h.1).2 c hc
  · decide
  · exact (good_printValue h.2).2 c hc

private theorem good_printSlopeCell {o : Option Slope} (h : o.all slopeOk = true) :
    Good (printSlopeCell o) := by
  cases o with
  | none => exact good_lit (by decide)
  | some s => exact good_printSlope (by simpa using h)

/-- The characters of a line of good words. -/
private theorem mem_intercalate {c : Char} :
    ∀ {ws : List (List Char)}, c ∈ [' '].intercalate ws → c = ' ' ∨ ∃ w ∈ ws, c ∈ w
  | [], hc => by simp at hc
  | [w], hc => .inr ⟨w, List.mem_cons_self, by simpa using hc⟩
  | w :: w' :: ws, hc => by
    rw [List.intercalate_cons_cons, List.mem_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact .inr ⟨w, List.mem_cons_self, hc⟩
    · exact .inl (List.mem_singleton.1 hc)
    · rcases mem_intercalate hc with h | ⟨v, hv, hcv⟩
      · exact .inl h
      · exact .inr ⟨v, List.mem_cons_of_mem _ hv, hcv⟩

/-- A line the printer writes: ASCII, without `|` and line breaks. -/
private def LineOk (l : List Char) : Prop :=
  ∀ c ∈ l, isAsciiChar c = true ∧ c ≠ '\n' ∧ c ≠ '|'

private theorem lineOk_intercalate {ws : List (List Char)} (h : ∀ w ∈ ws, Good w) :
    LineOk (' ' :: [' '].intercalate ws) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · decide
  rcases mem_intercalate hc with rfl | ⟨w, hw, hcw⟩
  · decide
  · obtain ⟨h1, -, h3, h4⟩ := (h w hw).2 c hcw
    exact ⟨h1, h3, h4⟩

/-- The words of a printed row or argument list. -/
private theorem words_blank_line {ws : List (List Char)} (h : ∀ w ∈ ws, Good w) :
    words (' ' :: [' '].intercalate ws) = ws := by
  have : words (' ' :: [' '].intercalate ws) = words ([' '].intercalate ws) := by
    simp [words, splitBy, isBlank]
  rw [this, words_line fun w hw => isWord_of_good (h w hw)]

private theorem kw_name_ok (k : Kw) :
    (k.name.toList.all fun c => isAsciiChar c && c != '\n' && c != '|' && c != ']') = true ∧
      (normKw k.name.toList == "comment char".toList) = false ∧
      Kw.ofName? k.name.toList = some k := by
  cases k <;> decide

private theorem kw_char (k : Kw) {c : Char} (hc : c ∈ k.name.toList) :
    isAsciiChar c = true ∧ c ≠ '\n' ∧ c ≠ '|' ∧ c ≠ ']' := by
  have := List.all_eq_true.1 (kw_name_ok k).1 c hc
  simpa only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] using this

/-- A block whose lines the reader reads back. -/
private def BlockOk (b : Block) : Prop :=
  (∀ a ∈ b.args, Good a) ∧ ∀ r ∈ b.rows, r ≠ [] ∧ ∀ w ∈ r, Good w

private theorem lineOk_blockLines {b : Block} (hb : BlockOk b) :
    ∀ l ∈ blockLines b, LineOk l := by
  intro l hl
  simp only [blockLines, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | ⟨r, hr, rfl⟩
  · intro c hc
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | rfl | hc
    · decide
    · obtain ⟨h1, h2, h3, -⟩ := kw_char b.kw hc
      exact ⟨h1, h2, h3⟩
    · decide
    · exact lineOk_intercalate hb.1 c (List.mem_cons.2 hc)
  · exact lineOk_intercalate (hb.2 r hr).2

private theorem stripComment_of {l : List Char} (h : LineOk l) : stripComment '|' l = l :=
  List.takeWhile_eq_self_iff.2 fun c hc => bne_iff_ne.2 (h c hc).2.2

private theorem bracket?_kwLine (k : Kw) (r : List Char) :
    bracket? ('[' :: k.name.toList ++ ']' :: r) = some (k.name.toList, r) := by
  have hp : ∀ c ∈ k.name.toList, (c != ']') = true := fun c hc =>
    bne_iff_ne.2 (kw_char k hc).2.2.2
  simp only [List.cons_append, bracket?, List.dropWhile_append_of_pos hp,
    List.takeWhile_append_of_pos hp]
  simp

/-- The items of a block. -/
private def blockItems (b : Block) : List Item := .kw b.kw b.args :: b.rows.map .row

private theorem lex_rows (seen : Bool) (rest : List (List Char)) :
    ∀ {rows : List (List (List Char))}, (∀ r ∈ rows, r ≠ [] ∧ ∀ w ∈ r, Good w) →
      lex '|' seen ((rows.map fun r => ' ' :: [' '].intercalate r) ++ rest) =
        (lex '|' seen rest >>= fun is => .ok (rows.map .row ++ is))
  | [], _ => by simp
  | r :: rows, h => by
    have hr := h r List.mem_cons_self
    have ih := lex_rows seen rest fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    have hl := lineOk_intercalate hr.2
    obtain ⟨w, r', rfl⟩ := List.exists_cons_of_ne_nil hr.1
    rw [List.map_cons, List.cons_append, lex]
    simp only [bracket?, stripComment_of hl, words_blank_line hr.2, List.head?_cons]
    simp only [ih]
    cases lex '|' seen rest <;> rfl

private theorem lex_blocks : ∀ {bs : List Block}, (∀ b ∈ bs, BlockOk b) → ∀ seen : Bool,
    lex '|' seen (bs.flatMap blockLines ++ [[]]) = .ok (bs.flatMap blockItems)
  | [], _, _ => rfl
  | b :: bs, h, seen => by
    have hb := h b List.mem_cons_self
    have ih := lex_blocks fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    have hl := lineOk_blockLines hb _ List.mem_cons_self
    have e : (b :: bs).flatMap blockLines ++ [[]] =
        ('[' :: b.kw.name.toList ++ ']' :: ' ' :: [' '].intercalate b.args) ::
          ((b.rows.map fun r => ' ' :: [' '].intercalate r) ++
            (bs.flatMap blockLines ++ [[]])) := by
      simp [blockLines]
    rw [e, lex, bracket?_kwLine, stripComment_of hl, bracket?_kwLine]
    simp only [(kw_name_ok b.kw).2.1, (kw_name_ok b.kw).2.2, kwOf,
      lex_rows true _ hb.2, ih, Bool.false_eq_true, ↓reduceIte]
    simp [words_blank_line hb.1, blockItems]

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
    simp only [List.cons_append, untilEnd, hb, Bool.false_eq_true, ↓reduceIte,
      untilEnd_append fun b' hb' => h b' (List.mem_cons_of_mem _ hb')]
    rfl

private theorem sectionize_subs (rest : List Block) :
    ∀ {subs : List Block}, (∀ b ∈ subs, b.kw.opens = false) →
      sectionize (subs ++ rest) = (subs ++ (sectionize rest).1, (sectionize rest).2)
  | [], _ => rfl
  | b :: subs, h => by
    simp only [List.cons_append, sectionize,
      sectionize_subs rest fun b' hb' => h b' (List.mem_cons_of_mem _ hb'),
      h b List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]

private theorem sectionHead_opens (s : Section) : (sectionHead s).kw.opens = true := by
  cases s <;> rfl

private theorem waveformBlock_kw (w : Waveform) :
    (waveformBlock w).kw = .risingWaveform ∨ (waveformBlock w).kw = .fallingWaveform := by
  unfold waveformBlock; cases w.rising <;> simp

private theorem modelSubs_kw (m : Model) : ∀ b ∈ modelSubs m, b.kw.isModelData = true := by
  intro b hb
  simp only [modelSubs, modelTables, List.mem_append, Option.mem_toList,
    Option.map_eq_some_iff, List.mem_map] at hb
  rcases hb with (((((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) |
    ⟨_, -, rfl⟩) | ⟨w, -, rfl⟩
  all_goals try rfl
  rcases waveformBlock_kw w with h | h <;> rw [h] <;> rfl

private theorem sectionSubs_kw (s : Section) :
    ∀ b ∈ sectionSubs s, b.kw.opens = false ∧ b.kw ≠ .end_ ∧ b.kw ≠ .ibisVer := by
  cases s with
  | component c => intro b hb; simp only [sectionSubs, componentSubs, List.mem_cons,
      List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> simp [Kw.opens]
  | model m =>
    intro b hb
    have h := modelSubs_kw m b hb
    revert h; cases b.kw <;> decide

private theorem sectionize_sections : ∀ ss : List Section,
    sectionize (ss.flatMap sectionBlocks) = ([], ss.map fun s => (sectionHead s, sectionSubs s))
  | [] => rfl
  | s :: ss => by
    simp only [List.flatMap_cons, sectionBlocks, List.cons_append, sectionize,
      sectionize_subs _ fun b hb => (sectionSubs_kw s b hb).1, sectionize_sections ss,
      sectionHead_opens, ↓reduceIte, List.append_nil, List.map_cons]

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
    simp +decide [pinRow, pinWords, pinPackage, cell_printCell h.2.1.1, cell_printCell h.2.1.2,
      cell_printCell h.2.2]

private theorem pins_print {ps : List Pin} (h : ∀ p ∈ ps, pinOk p = true) :
    pins ⟨.pin, pinHeader, ps.map pinWords⟩ = .ok ps := by
  have hm := mapM_comp_eq_ok (h := fun p => p) (f := pinRow ["R_pin".toList, "L_pin".toList,
    "C_pin".toList]) (g := pinWords) fun p hp => pinRow_pinWords (h p hp)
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

private theorem modelType_ok (t : ModelType) :
    t.name.toList ≠ ['='] ∧ ModelType.ofName? t.name.toList = some t ∧ wordOk t.name.toList := by
  cases t <;> decide

private theorem fixtureParam_ok (p : FixtureParam) :
    FixtureParam.ofName? p.name.toList = some p ∧ '_' ∈ p.name.toList ∧
      wordOk p.name.toList := by
  cases p <;> decide

private theorem ofName?_printValue (q : ℚ) : FixtureParam.ofName? (printValue q) = none := by
  unfold FixtureParam.ofName?
  rw [List.find?_eq_none]
  intro p _ hp
  exact not_mem_printValue (c := '_') (by decide) q (beq_iff_eq.1 hp ▸ (fixtureParam_ok p).2.1)

private theorem table_print {k : Kw} {t : List TableRow} (h : t.all rowOk = true) :
    table (tableBlock k t) = .ok t := by
  have hm := mapM_comp_eq_ok (h := fun r => r) (f := tableRow) (g := rowWords)
    fun r hr => tableRow_rowWords (List.all_eq_true.1 h r hr)
  simp [table, tableBlock, noArgs, hm]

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
  have h₁ : ∀ r ∈ fs.map fixtureWords, isFixtureRow r = true := by
    simp [isFixtureRow, fixtureWords, (fixtureParam_ok _).1]
  have h₂ : ∀ r ∈ tb.map rowWords, isFixtureRow r = false := by
    simp [isFixtureRow, rowWords, ofName?_printValue]
  obtain ⟨htw, hdw⟩ := append_takeWhile h₁ h₂
  have hfm := mapM_map_eq_ok (h := fun f => f) (l := fs) (g := fixtureWords) (f := fixtureRow)
    fun f hf' => by
      simp [fixtureRow, fixtureWords, (fixtureParam_ok _).1,
        dropEq_cons (printValue_ne_eq _), single, val_printValue (hv f hf')]
  have htm := mapM_map_eq_ok (h := fun r => r) (l := tb) (g := rowWords) (f := tableRow)
    fun r hr => tableRow_rowWords (ht r hr)
  have hw : ∀ k, waveform rising ⟨k, [], fs.map fixtureWords ++ tb.map rowWords⟩ =
      .ok ⟨rising, fs, tb⟩ := by
    intro k
    simp only [waveform, noArgs, List.isEmpty_nil, ↓reduceIte, htw, hdw]
    simp only [List.map_id'] at hfm htm
    simp [hfm, htm, hf]
  cases rising <;> simp [waveformOf, hw, waveformBlock]

private theorem modelSubs_filter (m : Model) {k : Kw}
    (hk : k ≠ .risingWaveform ∧ k ≠ .fallingWaveform) :
    (m.waveforms.map waveformBlock).filter (·.kw == k) = [] := by
  rw [List.filter_eq_nil_iff]
  intro b hb
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hb
  rcases waveformBlock_kw w with h | h <;> rw [h] <;> simp [Ne.symm hk.1, Ne.symm hk.2]

private theorem once_of_filter {k : Kw} {bs : List Block} {o : Option Block}
    (h : bs.filter (·.kw == k) = o.toList) : once k bs = .ok o := by
  unfold once; rw [h]; cases o <;> rfl

private theorem modelTables_waveformOf {m : Model} :
    ∀ b ∈ modelTables m, waveformOf b = .ok none := by
  intro b hb
  simp only [modelTables, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hb
  rcases hb with (((((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) |
    ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) <;> rfl

private theorem waveforms_print {m : Model} (h : m.waveforms.all waveformOk = true) :
    (modelSubs m).mapM waveformOf =
      .ok ((modelTables m).map (fun _ => none) ++ m.waveforms.map some) := by
  have h₁ := Except.mapM_eq_ok_map (g := fun _ => (none : Option Waveform))
    (modelTables_waveformOf (m := m))
  have h₂ := mapM_map_eq_ok (h := some) (g := waveformBlock) (f := waveformOf)
    (l := m.waveforms) fun w hw => waveformOf_print (List.all_eq_true.1 h w hw)
  rw [modelSubs, List.mapM_append, h₁, h₂]
  rfl

private theorem all_of_mem {α : Type} {p : α → Bool} {o : Option α} {a : α}
    (h : o.all p = true) (ha : a ∈ o) : p a = true := by
  rw [Option.mem_def] at ha; subst ha; simpa using h

private theorem filter_seg {α : Type} (f : α → Block) {k' : Kw} (hf : ∀ a, (f a).kw = k')
    (k : Kw) (o : Option α) :
    (o.map f).toList.filter (·.kw == k) = if k' = k then (o.map f).toList else [] := by
  cases o with
  | none => simp
  | some a => by_cases hk : k' = k <;> simp [hf, hk]

private theorem once_model {m : Model} {α : Type} (f : α → Block) {k : Kw}
    (_hf : ∀ a, (f a).kw = k) (o : Option α)
    (hseg : (modelSubs m).filter (·.kw == k) = (o.map f).toList) :
    once k (modelSubs m) = .ok (o.map f) := by
  rw [once_of_filter (o := o.map f) (by rw [hseg])]

private theorem readSection_model {m : Model} (h : m.isPrintable = true) :
    readSection (modelHead m, modelSubs m) = .ok (.model m, []) := by
  simp only [Model.isPrintable, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hc⟩, hvr⟩, hpd⟩, hpu⟩, hgc⟩, hpc⟩, hrp⟩, hwf⟩ := h
  have hchk : checkBlocks (modelSubs m) (fun k => k.isModelData || k.isModelNote || k.isText)
      "in a [Model]" = .ok () := by
    rw [checkBlocks, List.find?_eq_none.2 fun b hb => by simp [modelSubs_kw m b hb]]
  have hnotes : blockNotes (modelSubs m) (fun k => k.isModelNote || k.isText) = [] := by
    simp only [blockNotes, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro b hb
    have := modelSubs_kw m b hb
    revert this; cases b.kw <;> decide
  have hseg : ∀ k, k ≠ .risingWaveform ∧ k ≠ .fallingWaveform →
      (modelSubs m).filter (·.kw == k) =
        (if Kw.voltageRange = k then (m.voltageRange.map fun c =>
            (⟨.voltageRange, cornersWords c, []⟩ : Block)).toList else []) ++
        (if Kw.pulldown = k then (m.pulldown.map (tableBlock .pulldown)).toList else []) ++
        (if Kw.pullup = k then (m.pullup.map (tableBlock .pullup)).toList else []) ++
        (if Kw.gndClamp = k then (m.gndClamp.map (tableBlock .gndClamp)).toList else []) ++
        (if Kw.powerClamp = k then (m.powerClamp.map (tableBlock .powerClamp)).toList else []) ++
        (if Kw.ramp = k then (m.ramp.map fun r => (⟨.ramp, [], rampRows r⟩ : Block)).toList
          else []) := by
    intro k hk
    simp only [modelSubs, modelTables, List.filter_append, modelSubs_filter m hk,
      List.append_nil,
      filter_seg (fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block)) (fun _ => rfl),
      filter_seg (tableBlock .pulldown) (fun _ => rfl),
      filter_seg (tableBlock .pullup) (fun _ => rfl),
      filter_seg (tableBlock .gndClamp) (fun _ => rfl),
      filter_seg (tableBlock .powerClamp) (fun _ => rfl),
      filter_seg (fun r => (⟨.ramp, [], rampRows r⟩ : Block)) (fun _ => rfl)]
  have hvr' := once_model (fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block))
    (k := .voltageRange) (fun _ => rfl) m.voltageRange
    (by rw [hseg _ ⟨by decide, by decide⟩]; simp)
  have hpd' := once_model (tableBlock .pulldown) (k := .pulldown) (fun _ => rfl) m.pulldown
    (by rw [hseg _ ⟨by decide, by decide⟩]; simp)
  have hpu' := once_model (tableBlock .pullup) (k := .pullup) (fun _ => rfl) m.pullup
    (by rw [hseg _ ⟨by decide, by decide⟩]; simp)
  have hgc' := once_model (tableBlock .gndClamp) (k := .gndClamp) (fun _ => rfl) m.gndClamp
    (by rw [hseg _ ⟨by decide, by decide⟩]; simp)
  have hpc' := once_model (tableBlock .powerClamp) (k := .powerClamp) (fun _ => rfl) m.powerClamp
    (by rw [hseg _ ⟨by decide, by decide⟩]; simp)
  have hrp' := once_model (fun r => (⟨.ramp, [], rampRows r⟩ : Block)) (k := .ramp)
    (fun _ => rfl) m.ramp
    (by rw [hseg _ ⟨by decide, by decide⟩]; simp)
  have tbl : ∀ (k : Kw) (o : Option (List TableRow)), o.all (·.all rowOk) = true →
      (o.map (tableBlock k)).mapM table = .ok o := fun k o ho => by
    simpa using optionMapM_map (h := id) (g := tableBlock k) (f := table) (o := o)
      fun t ht => table_print (by simpa using all_of_mem ho ht)
  have hvr'' : (m.voltageRange.map fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block)).mapM
      voltageRange = .ok m.voltageRange := by
    simpa using optionMapM_map (h := id) (o := m.voltageRange) (f := voltageRange)
      (g := fun c => (⟨.voltageRange, cornersWords c, []⟩ : Block))
      fun c hc' => by simp [voltageRange, corners_cornersWords (all_of_mem hvr hc')]
  have hrp'' : (m.ramp.map fun r => (⟨.ramp, [], rampRows r⟩ : Block)).mapM ramp = .ok m.ramp := by
    simpa using optionMapM_map (h := id) (o := m.ramp) (f := ramp)
      (g := fun r => (⟨.ramp, [], rampRows r⟩ : Block))
      fun r hr' => ramp_print (all_of_mem hrp hr')
  have hmt := modelType_ok m.modelType
  simp +decide [readSection, modelHead, readModel, hchk, rowNotes, rowNote, needRow, rowArgs,
    hvr', hpd', hpu', hgc', hpc', hrp', hvr'', hrp'', tbl _ _ hpd, tbl _ _ hpu, tbl _ _ hgc,
    tbl _ _ hpc, waveforms_print hwf, hnotes, dropEq_cornersWords,
    corners_cornersWords hc, dropEq_cons hmt.1, hmt.2.1, modelIgnoredRows, List.reduceOption]

/-! ### The round trip -/

private theorem good_cornersWords {c : Corners} (h : cornersOk c = true) :
    ∀ w ∈ cornersWords c, Good w := by
  simp only [cornersOk, Bool.and_eq_true] at h
  simp only [cornersWords, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl)
  · exact good_printValue h.1.1
  · exact good_printCell h.1.2
  · exact good_printCell h.2

private theorem good_rowWords {r : TableRow} (h : rowOk r = true) : ∀ w ∈ rowWords r, Good w := by
  simp only [rowOk, Bool.and_eq_true] at h
  simp only [rowWords, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl | rfl)
  · exact good_printValue h.1.1.1
  · exact good_printCell h.1.1.2
  · exact good_printCell h.1.2
  · exact good_printCell h.2

private theorem good_slopeWords {s : SlopeCorners} (h : slopeCornersOk s = true) :
    ∀ w ∈ slopeWords s, Good w := by
  simp only [slopeCornersOk, Bool.and_eq_true] at h
  simp only [slopeWords, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl)
  · exact good_printSlope h.1.1
  · exact good_printSlopeCell h.1.2
  · exact good_printSlopeCell h.2

private theorem rowOk_cons {n : String} (hn : wordOk n.toList = true) {ws : List (List Char)}
    (h : ∀ w ∈ ws, Good w) : n.toList :: ws ≠ [] ∧ ∀ w ∈ n.toList :: ws, Good w :=
  ⟨List.cons_ne_nil _ _, fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact good_lit hn
    · exact h w hw⟩

private theorem blockOk_table {k : Kw} {t : List TableRow} (h : t.all rowOk = true) :
    BlockOk (tableBlock k t) := by
  refine ⟨by simp [tableBlock], fun r hr => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  exact ⟨by simp [rowWords], good_rowWords (List.all_eq_true.1 h x hx)⟩

private theorem blockOk_sectionBlocks {s : Section} (h : s.isPrintable = true) :
    ∀ b ∈ sectionBlocks s, BlockOk b := by
  cases s with
  | component c =>
    simp only [Section.isPrintable, Component.isPrintable, Bool.and_eq_true,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hn, hr⟩, hl⟩, hc⟩, hp⟩ := h
    simp only [sectionBlocks, sectionHead, sectionSubs, componentHead, componentSubs,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl)
    · exact ⟨fun a ha => good_of_wordOk (hn a ha), by simp⟩
    · refine ⟨by simp, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl)
      · exact rowOk_cons (by decide) (good_cornersWords hr)
      · exact rowOk_cons (by decide) (good_cornersWords hl)
      · exact rowOk_cons (by decide) (good_cornersWords hc)
    · have hph : pinHeader.all wordOk = true := by decide
      refine ⟨fun a ha => good_of_wordOk (List.all_eq_true.1 hph a ha), fun r hr => ?_⟩
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hr
      have hpo := hp p hp'
      simp only [pinOk, Bool.and_eq_true] at hpo
      refine ⟨by simp [pinWords], fun w hw => ?_⟩
      simp only [pinWords, List.cons_append, List.mem_cons, List.nil_append] at hw
      rcases hw with rfl | rfl | rfl | hw
      · exact good_of_wordOk hpo.1.1.1
      · exact good_of_wordOk hpo.1.1.2
      · exact good_of_wordOk hpo.1.2
      · rcases hpp : p.package with _ | ⟨r, l, c⟩
        · simp [hpp] at hw
        · simp only [hpp, Option.all_some, Bool.and_eq_true] at hw hpo
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact good_printCell hpo.2.1.1
          · exact good_printCell hpo.2.1.2
          · exact good_printCell hpo.2.2
  | model m =>
    simp only [Section.isPrintable, Model.isPrintable, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hc⟩, hvr⟩, hpd⟩, hpu⟩, hgc⟩, hpc⟩, hrp⟩, hwf⟩ := h
    intro b hb
    simp only [sectionBlocks, sectionHead, sectionSubs, List.mem_cons] at hb
    rcases hb with rfl | hb
    · refine ⟨fun a ha => ?_, ?_⟩
      · simp only [modelHead, List.mem_singleton] at ha; subst ha; exact good_of_wordOk hn
      simp only [modelHead, List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · refine rowOk_cons (by decide) fun w hw => ?_
        simp only [List.mem_singleton] at hw; subst hw
        exact good_of_wordOk (modelType_ok m.modelType).2.2
      · exact rowOk_cons (by decide) (good_cornersWords hc)
    simp only [modelSubs, modelTables, List.mem_append, Option.mem_toList,
      Option.map_eq_some_iff, List.mem_map] at hb
    rcases hb with (((((⟨c, hc', rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) |
      ⟨t, ht, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨w, hw, rfl⟩
    · exact ⟨good_cornersWords (by simpa [hc'] using hvr), by simp⟩
    · exact blockOk_table (by simpa [ht] using hpd)
    · exact blockOk_table (by simpa [ht] using hpu)
    · exact blockOk_table (by simpa [ht] using hgc)
    · exact blockOk_table (by simpa [ht] using hpc)
    · have hro : rampOk r = true := by simpa [hr] using hrp
      simp only [rampOk, Bool.and_eq_true] at hro
      refine ⟨by simp, fun row hrow => ?_⟩
      simp only [rampRows, List.mem_append] at hrow
      rcases hrow with (hrow | hrow) | hrow
      · cases hx : r.rise <;> simp only [hx, optRow, List.not_mem_nil, List.mem_singleton] at hrow
        subst hrow
        exact rowOk_cons (by decide) (good_slopeWords (by simpa [hx] using hro.1.1))
      · cases hx : r.fall <;> simp only [hx, optRow, List.not_mem_nil, List.mem_singleton] at hrow
        subst hrow
        exact rowOk_cons (by decide) (good_slopeWords (by simpa [hx] using hro.1.2))
      · cases hx : r.rLoad <;> simp only [hx, optRow, List.not_mem_nil, List.mem_singleton] at hrow
        subst hrow
        refine rowOk_cons (by decide) fun v hv => ?_
        simp only [List.mem_singleton] at hv; subst hv
        exact good_printValue (by simpa [hx] using hro.2)
    · have hwo := List.all_eq_true.1 hwf w hw
      simp only [waveformOk, Bool.and_eq_true, List.all_eq_true] at hwo
      refine ⟨by simp [waveformBlock], fun row hrow => ?_⟩
      simp only [waveformBlock, List.mem_append, List.mem_map] at hrow
      rcases hrow with ⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩
      · refine ⟨by simp [fixtureWords], fun v hv => ?_⟩
        simp only [fixtureWords, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact good_of_wordOk (fixtureParam_ok f.param).2.2
        · exact good_printValue (hwo.1.2 f hf)
      · exact ⟨by simp [rowWords], good_rowWords (hwo.2 x hx)⟩

private theorem blockOk_toBlocks {F : IbisFile} (h : F.isPrintable = true) :
    ∀ b ∈ toBlocks F, BlockOk b := by
  simp only [IbisFile.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  intro b hb
  simp only [toBlocks, List.mem_cons, List.mem_append, List.mem_flatMap] at hb
  rcases hb with rfl | ⟨s, hs, hb⟩ | rfl | hb
  · refine ⟨fun a ha => ?_, by simp⟩
    simp only [List.mem_singleton] at ha; subst ha
    have hv : versions.all wordOk = true := by decide
    exact good_of_wordOk (List.all_eq_true.1 hv _ (List.contains_iff_mem.1 h.1))
  · exact blockOk_sectionBlocks (h.2 s hs) b hb
  · exact ⟨by simp, by simp⟩
  · exact absurd hb List.not_mem_nil

private theorem readBlocks_toBlocks {F : IbisFile} (h : F.isPrintable = true) :
    readBlocks (toBlocks F) = .ok ⟨F, []⟩ := by
  simp only [IbisFile.isPrintable, Bool.and_eq_true, List.all_eq_true] at h
  have hend : ∀ b ∈ F.sections.flatMap sectionBlocks, b.kw ≠ .end_ := by
    intro b hb
    obtain ⟨s, -, hb⟩ := List.mem_flatMap.1 hb
    rcases List.mem_cons.1 hb with rfl | hb
    · cases s <;> simp [sectionHead, componentHead, modelHead]
    · exact (sectionSubs_kw s b hb).2.1
  have hsec := mapM_map_eq_ok (f := readSection) (g := fun s => (sectionHead s, sectionSubs s))
    (h := fun s => (s, [])) (l := F.sections) fun s hs => by
      cases s with
      | component c => exact readSection_component (h.2 _ hs)
      | model m => exact readSection_model (h.2 _ hs)
  simp only [readBlocks, toBlocks, h.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    untilEnd_append hend, Except.ok_bind]
  rw [sectionize_sections]
  simp [checkBlocks, blockNotes, hsec, Function.comp_def]

/-- **The round trip**: the reader reads back the printed text of every printable file, with no
notes. -/
theorem parse_print {F : IbisFile} (h : F.isPrintable = true) : parse (print F) = .ok ⟨F, []⟩ := by
  have hbs := blockOk_toBlocks h
  have hls : ∀ l ∈ (toBlocks F).flatMap blockLines, LineOk l := by
    intro l hl
    obtain ⟨b, hb, hl⟩ := List.mem_flatMap.1 hl
    exact lineOk_blockLines (hbs b hb) l hl
  have hascii : (((toBlocks F).flatMap blockLines).flatMap (· ++ ['\n'])).all isAsciiChar := by
    rw [List.all_eq_true]
    intro c hc
    obtain ⟨l, hl, hc⟩ := List.mem_flatMap.1 hc
    rcases List.mem_append.1 hc with hc | hc
    · exact (hls l hl c hc).1
    · simp only [List.mem_singleton] at hc; subst hc; rfl
  have hlines : lines (((toBlocks F).flatMap blockLines).flatMap (· ++ ['\n'])) =
      (toBlocks F).flatMap blockLines ++ [[]] := by
    have := lines_flatMap [] (ls := (toBlocks F).flatMap blockLines)
      fun l hl c hc => beq_eq_false_iff_ne.2 (hls l hl c hc).2.1
    rw [List.append_nil] at this
    exact this
  rw [parse, print, String.toList_ofList]
  simp only [hascii, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlines, lex_blocks hbs]
  simp [group_blocks, readBlocks_toBlocks h]

end RoundTrip

end Cslib.Electrical.Ibis
