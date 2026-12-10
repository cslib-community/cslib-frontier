/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.NetlistText
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.GetD

/-!
# Printing digital netlists, with a round-trip theorem

A printer `Cslib.Digital.Text.print` for the netlists read by `Cslib.Digital.Text.parse`, and
the theorem that the reader reads back what the printer writes: `parse (print P) = .ok P` for
every `P` in the printable normal form (`Cslib.Digital.Text.parse_print`). As for the analog
netlist printer, this is one direction: it is not proved here that every netlist that `parse`
returns is in the normal form, which is decidable and checked for the netlists of the tests.
The lines and words of the text are those of the analog netlist text
(`Cslib.Electrical.Text.line`, `Cslib.Electrical.Text.words_line`).

Only the normal form is exposed to importing modules, so that the kernel can decide it; the
cards that `print` writes are private to this module.

**The text.** `print P` writes the title line `.title netlist`, a line `.input net` per input,
a line `inst dff q d` per flip-flop, a line `inst type y a [b]` per gate (in the order of
`P.netlist.gates`, with the type in lower case; a lookup table is `inst lut4 y a b c d init`,
with its truth table in binary, the most significant bit first), and `.end`.

**The normal form** (`Cslib.Digital.Text.ParsedNetlist.isPrintable`): the netlist is well
formed (`Cslib.Digital.Netlist.WellFormed`, so the gates are in topological order); there is a
net name per signal and an instance name per flip-flop and per gate; the net names are well
formed and distinct; and the instance names are well formed, distinct and do not start with
`.`.

## Main definitions

* `Cslib.Digital.Text.print`, `Cslib.Digital.Text.ParsedNetlist.isPrintable`.

## Main statements

* `Cslib.Digital.Text.parse_print`: the round trip.
-/

public section

namespace Cslib.Digital.Text

open Cslib.Electrical.Text (lines lower isName isBlank line IsWord isWord_lit isWord_of_name
  lines_netlistText readCards_print lower_ne_dot_cons)

/-! ### The printer -/

/-- The type of a gate, as written. -/
private def keyword : Op → List Char
  | .not => "not".toList
  | .and => "and".toList
  | .or => "or".toList
  | .xor => "xor".toList
  | .xnor => "xnor".toList
  | .lut4 _ => "lut4".toList

/-- The truth table of a lookup table in binary, the most significant bit first. -/
private def initWord (v : BitVec 16) : List Char :=
  List.ofFn fun i : Fin 16 => if v.getMsbD i then '1' else '0'

/-- The words after the operands of a gate: the truth table of a lookup table. -/
private def params : Op → List (List Char)
  | .lut4 v => [initWord v]
  | _ => []

/-- The words of a card. -/
private def cardWords : Card → List (List Char)
  | .input n => [".input".toList, n]
  | .dff c => [c.inst, "dff".toList, c.q, c.d]
  | .gate c => c.inst :: keyword c.op :: c.out :: (c.args ++ params c.op)

/-- The name of net `k`. -/
private def netName (names : List (List Char)) (k : ℕ) : List Char := names.getD k []

/-- The card of flip-flop `i`. -/
private def flipFlopCard (P : ParsedNetlist) (i : ℕ) : FlipFlopCard :=
  ⟨P.regInsts.getD i [], P.regNames.getD i [], netName P.netNames (P.netlist.next.getD i 0)⟩

/-- The card of gate `j`. -/
private def gateCard (P : ParsedNetlist) (j : ℕ) : GateCard :=
  ⟨P.gateInsts.getD j [], P.gateNames.getD j [], (P.netlist.gates.getD j (.not, [])).1,
    (P.netlist.gates.getD j (.not, [])).2.map (netName P.netNames)⟩

/-- The cards of a netlist: its inputs, its flip-flops, then its gates. -/
private def toCards (P : ParsedNetlist) : List Card :=
  P.inputNames.map .input ++ (List.range P.netlist.regs).map (.dff ∘ flipFlopCard P) ++
    (List.range P.netlist.gates.length).map (.gate ∘ gateCard P)

/-- The text of a list of cards: a title line, a line per card, and `.end`. -/
private def printCards (cs : List Card) : List Char :=
  line [".title".toList, "netlist".toList] ++ cs.flatMap (fun c => line (cardWords c)) ++
    line [".end".toList]

/-- **The printer.** -/
def print (P : ParsedNetlist) : String := String.ofList (printCards (toCards P))

/-! ### The normal form -/

/-- Whether an instance name is printable: well formed and not starting with `.`. -/
@[expose] def isInstName (w : List Char) : Bool := isName w && w.head? != some '.'

/-- **The printable normal form**; see the module documentation. -/
@[expose] def ParsedNetlist.isPrintable (P : ParsedNetlist) : Bool :=
  P.netlist.WellFormed && P.inputNames.length == P.netlist.inputs &&
    P.regNames.length == P.netlist.regs && P.regInsts.length == P.netlist.regs &&
    P.gateNames.length == P.netlist.gates.length &&
    P.gateInsts.length == P.netlist.gates.length &&
    P.netNames.all isName && P.netNames.Nodup &&
    (P.regInsts ++ P.gateInsts).all isInstName && (P.regInsts ++ P.gateInsts).Nodup

/-! ### Reading back the cards -/

section RoundTrip

/-- Whether the printer writes a card in a form that the reader reads back. -/
private def Card.Printable : Card → Prop
  | .input n => isName n = true
  | .dff c => isInstName c.inst = true ∧ isName c.q = true ∧ isName c.d = true
  | .gate c => isInstName c.inst = true ∧ isName c.out = true ∧ (∀ a ∈ c.args, isName a = true) ∧
      c.args.length = signature.Arity c.op

private theorem mem_initWord {v : BitVec 16} {c : Char} (hc : c ∈ initWord v) :
    c = '0' ∨ c = '1' := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
  split <;> simp

private theorem isName_of_mem_params {op : Op} {w : List Char} (hw : w ∈ params op) :
    isName w = true := by
  cases op with
  | lut4 v =>
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    have hc : (initWord v).all Cslib.Electrical.Text.isNameChar = true :=
      List.all_eq_true.2 fun c hc => by rcases mem_initWord hc with rfl | rfl <;> rfl
    have hi : ¬List.IsInfix ['/', '/'] (initWord v) := fun h => by
      rcases mem_initWord (h.subset (List.mem_cons_self ..)) with h | h <;> cases h
    rw [isName, hc, decide_eq_false hi]
    simp [initWord]
  | _ => simp [params] at hw

private theorem isWord_cardWords {c : Card} (hc : c.Printable) : ∀ w ∈ cardWords c, IsWord w := by
  have hlit {w : List Char} (h : w.all (fun c => !isBlank c && c != '\n') = true) (hne : w ≠ []) :
    IsWord w := isWord_lit hne h
  have hinst {w : List Char} (h : isInstName w = true) : IsWord w :=
    isWord_of_name (by simp only [isInstName, Bool.and_eq_true] at h; exact h.1)
  intro w hw
  cases c with
  | input n =>
    simp only [cardWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hlit (by decide) (by simp)
    · exact isWord_of_name hc
  | dff c =>
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [cardWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hinst h1
    · exact hlit (by decide) (by simp)
    · exact isWord_of_name h2
    · exact isWord_of_name h3
  | gate c =>
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [cardWords, List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact hinst h1
    · cases c.op <;> exact hlit (by simp only [keyword]; decide) (by simp [keyword])
    · exact isWord_of_name h2
    · rcases List.mem_append.1 hw with hw | hw
      · exact isWord_of_name (h3.1 w hw)
      · exact isWord_of_name (isName_of_mem_params hw)

private theorem lower_keyword_ne (op : Op) : lower (keyword op) ≠ "dff".toList := by
  cases op <;> simp only [keyword] <;> decide

private theorem initOf_initWord (v : BitVec 16) : initOf (initWord v) = some v := by
  have hlen : (initWord v).length = 16 := by simp [initWord]
  have hall : (initWord v).all (fun c => c == '0' || c == '1') = true :=
    List.all_eq_true.2 fun c hc => by rcases mem_initWord hc with rfl | rfl <;> rfl
  rw [initOf, dite_eq_left_of_eq_true (eq_true ⟨hlen, hall⟩), Option.some.injEq]
  refine BitVec.eq_of_getMsbD_eq fun i hi => ?_
  rw [BitVec.getMsbD_cast, BitVec.getMsbD_ofBoolListBE, List.getD_eq_getElem _ _ (by simpa)]
  simp only [initWord, List.getElem_map, List.getElem_ofFn]
  split <;> simp_all

/-- **Reading a printed gate line**: the words after the instance name give back the gate. -/
private theorem instCard_gate {inst out : List Char} {op : Op} {args : List (List Char)}
    (hinst : isName inst = true) (hall : (out :: (args ++ params op)).all isName = true)
    (hlen : args.length = signature.Arity op) :
    instCard inst (keyword op :: out :: (args ++ params op)) =
      .ok (.gate ⟨inst, out, op, args⟩) := by
  cases op with
  | lut4 v =>
    match args, hlen with
    | [a, b, c, d], _ =>
      simp only [params, List.cons_append, List.nil_append] at hall ⊢
      rw [instCard]
      simp only [hinst, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, keyword]
      simp [lower, initOf_initWord]
  | not =>
    match args, hlen with
    | [a], _ =>
      simp only [params, List.append_nil] at hall ⊢
      rw [instCard]
      simp only [hinst, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, keyword]
      simp [lower, opOf]
  | and | or | xor | xnor =>
    match args, hlen with
    | [a, b], _ =>
      simp only [params, List.append_nil, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at hall ⊢
      simp [instCard, hinst, hall, keyword, lower, opOf]

private theorem instCard_cardWords {c : Card} (hc : c.Printable) (hi : ∀ n, c ≠ .input n) :
    ∃ inst ws, cardWords c = inst :: ws ∧ inst.head? ≠ some '*' ∧ inst.head? ≠ some '.' ∧
      instCard inst ws = .ok c := by
  have hhead {w : List Char} (h : isInstName w = true) :
      w.head? ≠ some '*' ∧ w.head? ≠ some '.' := by
    simp only [isInstName, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    refine ⟨fun hs => ?_, h.2⟩
    rcases w with _ | ⟨d, w⟩
    · simp at hs
    · simp only [List.head?_cons, Option.some.injEq] at hs
      subst hs
      simp [isName, Cslib.Electrical.Text.isNameChar] at h
  cases c with
  | input n => exact absurd rfl (hi n)
  | dff c =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨c.inst, _, rfl, (hhead h1).1, (hhead h1).2, ?_⟩
    have h1' : isName c.inst = true := by
      simp only [isInstName, Bool.and_eq_true] at h1; exact h1.1
    simp [instCard, h1', h2, h3, lower]
  | gate c =>
    obtain ⟨h1, h2, h3, h4⟩ := hc
    refine ⟨c.inst, _, rfl, (hhead h1).1, (hhead h1).2, ?_⟩
    have h1' : isName c.inst = true := by
      simp only [isInstName, Bool.and_eq_true] at h1; exact h1.1
    have hall : (c.out :: (c.args ++ params c.op)).all isName = true := by
      simp only [List.all_cons, h2, Bool.true_and, List.all_append, Bool.and_eq_true]
      exact ⟨List.all_eq_true.2 h3, List.all_eq_true.2 fun w hw => isName_of_mem_params hw⟩
    exact instCard_gate h1' hall h4

private theorem cards_cardWords {cs : List Card} (hcs : ∀ c ∈ cs, c.Printable) :
    cards ((cs.map fun c => [' '].intercalate (cardWords c)) ++
      [' '].intercalate [".end".toList] :: [[]]) = .ok cs :=
  readCards_print fun c hc => by
    have hw := isWord_cardWords (hcs c hc)
    replace hc := hcs c hc
    rcases c with n | c | c
    · have hn : isName n = true := hc
      refine ⟨".input".toList, [n], rfl, hw, by decide, by decide, ?_⟩
      simp +decide [cardOf, hn]
    all_goals
      obtain ⟨inst, ws, hcw, hs, hd, hcard⟩ := instCard_cardWords hc (fun _ h => by cases h)
      refine ⟨inst, ws, hcw, hcw ▸ hw, hs, lower_ne_dot_cons hd, ?_⟩
      simp only [cardOf, beq_iff_eq, hd, ↓reduceIte, hcard]

private theorem lines_printCards {cs : List Card} (hcs : ∀ c ∈ cs, c.Printable) :
    lines (printCards cs) = [' '].intercalate [".title".toList, "netlist".toList] ::
      ((cs.map fun c => [' '].intercalate (cardWords c)) ++
        [' '].intercalate [".end".toList] :: [[]]) := by
  simpa [printCards, List.flatMap_map, Function.comp_def] using
    lines_netlistText (rows := cs.map cardWords)
      (by simpa using fun c hc => isWord_cardWords (hcs c hc))

/-- **The reader reads back the printed cards**, before resolving their names. -/
private theorem parse_printCards {cs : List Card} (hcs : ∀ c ∈ cs, c.Printable) :
    parse (String.ofList (printCards cs)) = resolve cs := by
  rw [parse, String.toList_ofList, lines_printCards hcs, List.tail_cons]
  simp only [cards_cardWords hcs]

/-! ### Resolving the printed names -/

private theorem firstDup_eq_none : ∀ {l : List (List Char)}, l.Nodup → firstDup l = none
  | [], _ => rfl
  | w :: ws, h => by
    rw [List.nodup_cons] at h
    simp [firstDup, h.1, firstDup_eq_none h.2]

/-- **Sorting keeps sorted gates**: if the operands of each gate are available or outputs of
earlier gates, `schedule` returns the gates unchanged. -/
private theorem schedule_sorted : ∀ (gs : List GateCard) (avail : List (List Char)),
    (∀ j (h : j < gs.length), ∀ a ∈ gs[j].args, a ∈ avail ++ (gs.take j).map (·.out)) →
      schedule avail gs.length gs = .ok gs
  | [], _, _ => rfl
  | c :: gs, avail, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.append_nil] at h0
    have hready : ready avail c = true := by
      simpa [ready] using h0
    have ih := schedule_sorted gs (avail ++ [c.out]) fun j hj a ha => by
      simpa using h (j + 1) (by simp; omega) a (by simpa using ha)
    simp only [List.length_cons, schedule, List.find?_cons_of_pos (l := gs) hready,
      List.erase_cons_head, ih]

private theorem map_range_getD {l : List (List Char)} {n : ℕ} (h : l.length = n) :
    (List.range n).map (fun i => l.getD i []) = l :=
  h ▸ List.map_getD_range l []

/-! The cards of each kind. -/

private theorem inputsOf_toCards (P : ParsedNetlist) : inputsOf (toCards P) = P.inputNames := by
  simp [inputsOf, toCards, List.filterMap_append, List.filterMap_map, Function.comp_def]

private theorem flipFlopsOf_toCards (P : ParsedNetlist) :
    flipFlopsOf (toCards P) = (List.range P.netlist.regs).map (flipFlopCard P) := by
  simp [flipFlopsOf, toCards, List.filterMap_append, List.filterMap_map, Function.comp_def]

private theorem gatesOf_toCards (P : ParsedNetlist) :
    gatesOf (toCards P) = (List.range P.netlist.gates.length).map (gateCard P) := by
  simp [gatesOf, toCards, List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- **The round trip**: a netlist in the printable normal form is read back from its text. -/
theorem parse_print {P : ParsedNetlist} (h : P.isPrintable = true) : parse (print P) = .ok P := by
  simp only [ParsedNetlist.isPrintable, Netlist.WellFormed, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, Netlist.signalCount] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcode, hnext⟩, hins⟩, hrn⟩, hri⟩, hgn⟩, hgi⟩, hnames⟩, hnd⟩, hinst⟩, hind⟩ :=
    h
  replace hnd : P.netNames.Nodup := of_decide_eq_true hnd
  replace hind : (P.regInsts ++ P.gateInsts).Nodup := of_decide_eq_true hind
  replace hnext : ∀ x ∈ P.netlist.next, x < P.netlist.inputs + P.netlist.regs +
      P.netlist.gates.length := fun x hx => of_decide_eq_true (hnext x hx)
  have hgates (j : ℕ) (hj : j < P.netlist.gates.length) :
      (P.netlist.gates.getD j (.not, [])).2.length =
          signature.Arity (P.netlist.gates.getD j (.not, [])).1 ∧
        ∀ b ∈ (P.netlist.gates.getD j (.not, [])).2, b < P.netlist.inputs + P.netlist.regs + j := by
    rw [List.getD_eq_getElem _ _ hj]
    simpa using (Circuits.codeCheck_eq_true_iff.1 hcode).getElem j hj
  have hlen : P.netNames.length = P.netlist.inputs + P.netlist.regs + P.netlist.gates.length := by
    simp only [ParsedNetlist.netNames, List.length_append, hins, hrn, hgn]
  have hnextD (i : ℕ) (hi : i < P.netlist.regs) : P.netlist.next.getD i 0 < P.netNames.length := by
    rw [hlen, List.getD_eq_getElem _ _ hi]; exact hnext _ (List.getElem_mem hi)
  have hgateD (j : ℕ) (hj : j < P.netlist.gates.length) (b : ℕ)
      (hb : b ∈ (P.netlist.gates.getD j (.not, [])).2) : b < P.netNames.length := by
    have := (hgates j hj).2 b hb; omega
  have hname {k : ℕ} (hk : k < P.netNames.length) : netName P.netNames k ∈ P.netNames :=
    List.getD_mem [] hk
  have hidx {k : ℕ} (hk : k < P.netNames.length) :
      P.netNames.idxOf (netName P.netNames k) = k := by
    simp only [netName, List.getD_eq_getElem _ _ hk]
    exact hnd.idxOf_getElem k hk
  -- every pin of a printed card is connected to a named net
  have hdmem {i : ℕ} (hi : i < P.netlist.regs) : (flipFlopCard P i).d ∈ P.netNames :=
    hname (hnextD i hi)
  have hamem {j : ℕ} (hj : j < P.netlist.gates.length) : ∀ a ∈ (gateCard P j).args,
      a ∈ P.netNames := by
    simp only [gateCard, List.mem_map]
    rintro _ ⟨b, hb, rfl⟩
    exact hname (hgateD j hj b hb)
  -- the cards are printable
  have hprint : ∀ c ∈ toCards P, c.Printable := by
    intro c hc
    simp only [toCards, List.mem_append, List.mem_map, List.mem_range, Function.comp_apply] at hc
    rcases hc with (⟨n, hn, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩
    · exact hnames n (List.mem_append_left _ (List.mem_append_left _ hn))
    · exact ⟨hinst _ (List.mem_append_left _ (List.getD_mem [] (by omega))),
        hnames _ (List.mem_append_left _ (List.mem_append_right _ (List.getD_mem [] (by omega)))),
        hnames _ (hdmem hi)⟩
    · exact ⟨hinst _ (List.mem_append_right _ (List.getD_mem [] (by omega))),
        hnames _ (List.mem_append_right _ (List.getD_mem [] (by omega))),
        fun a ha => hnames _ (hamem hj a ha), by simpa [gateCard] using (hgates j hj).1⟩
  rw [print, parse_printCards hprint]
  have hfi : ((List.range P.netlist.regs).map (flipFlopCard P)).map (·.inst) = P.regInsts :=
    (List.map_map ..).trans (map_range_getD hri)
  have hfq : ((List.range P.netlist.regs).map (flipFlopCard P)).map (·.q) = P.regNames :=
    (List.map_map ..).trans (map_range_getD hrn)
  have hgi' : ((List.range P.netlist.gates.length).map (gateCard P)).map (·.inst) =
      P.gateInsts := (List.map_map ..).trans (map_range_getD hgi)
  have hgo : ((List.range P.netlist.gates.length).map (gateCard P)).map (·.out) =
      P.gateNames := (List.map_map ..).trans (map_range_getD hgn)
  have hnn : P.inputNames ++ P.regNames ++ P.gateNames = P.netNames := rfl
  -- every pin is connected to a driven net
  have hdriven : ((((List.range P.netlist.regs).map (flipFlopCard P)).map (·.d) ++
      ((List.range P.netlist.gates.length).map (gateCard P)).flatMap (·.args)).find?
        (!P.netNames.contains ·)) = none := by
    rw [List.find?_eq_none]
    intro w hw
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hw
    rcases hw with ⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, hw⟩
    · simp [hdmem hi]
    · simp [hamem hj w hw]
  -- the gates are already sorted
  have hsorted := schedule_sorted ((List.range P.netlist.gates.length).map (gateCard P))
    (P.inputNames ++ P.regNames) (fun j hj a ha => by
      simp only [List.length_map, List.length_range] at hj
      simp only [List.getElem_map, List.getElem_range, gateCard, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have hbn := hgateD j hj b hb
      -- the nets before gate `j` are a prefix of the net names
      rw [List.map_take, hgo, ← List.take_length_add_append, hnn,
        List.mem_take_iff_idxOf_lt (hname hbn), hidx hbn]
      simpa [hins, hrn] using (hgates j hj).2 b hb)
  simp only [resolve, inputsOf_toCards, flipFlopsOf_toCards, gatesOf_toCards, hfi, hgi', hfq,
    hgo, hnn, firstDup_eq_none hind, firstDup_eq_none hnd, hdriven, hsorted, toParsed]
  -- numbering the nets gives back the netlist
  have hnext' : ((List.range P.netlist.regs).map (flipFlopCard P)).map
      (P.netNames.idxOf ·.d) = P.netlist.next := by
    conv_rhs => rw [← List.map_getD_range P.netlist.next 0]
    rw [List.map_map]
    exact List.map_congr_left fun i hi => hidx (hnextD i (List.mem_range.1 hi))
  have hgates' : ((List.range P.netlist.gates.length).map (gateCard P)).map
      (fun c => (c.op, c.args.map P.netNames.idxOf)) = P.netlist.gates := by
    conv_rhs => rw [← List.map_getD_range P.netlist.gates (.not, [])]
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    replace hj := List.mem_range.1 hj
    simp only [Function.comp_apply, gateCard, List.map_map]
    refine Prod.ext rfl ?_
    conv_rhs => rw [← List.map_id (P.netlist.gates.getD j (.not, [])).2]
    exact List.map_congr_left fun b hb => hidx (hgateD j hj b hb)
  rw [hnext', hgates', hins]

end RoundTrip

end Cslib.Digital.Text
