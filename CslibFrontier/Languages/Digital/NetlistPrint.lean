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
`P.netlist.gates`, with the type in lower case), and `.end`.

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

open Cslib.Electrical.Text (lines words lower isName isBlank line IsWord words_line
  newline_not_mem_line isWord_lit isWord_of_name lines_flatMap splitBy)

/-! ### The printer -/

/-- The type of a gate, as written. -/
private def keyword : Op → List Char
  | .not => "not".toList
  | .and => "and".toList
  | .or => "or".toList
  | .xor => "xor".toList
  | .xnor => "xnor".toList

/-- The words of a card. -/
private def cardWords : Card → List (List Char)
  | .input n => [".input".toList, n]
  | .dff c => [c.inst, "dff".toList, c.q, c.d]
  | .gate c => c.inst :: keyword c.op :: c.out :: c.args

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
    · exact isWord_of_name (h3.1 w hw)

private theorem opOf_keyword (op : Op) : opOf (lower (keyword op)) = some op := by
  cases op <;> rfl

private theorem lower_keyword_ne (op : Op) : lower (keyword op) ≠ "dff".toList := by
  cases op <;> simp only [keyword] <;> decide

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
    have hall : (keyword c.op :: c.out :: c.args).tail.all isName = true := by
      simp only [List.tail_cons, List.all_cons, h2, Bool.true_and]
      exact List.all_eq_true.2 h3
    simp only [instCard, h1', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.tail_cons] at hall ⊢
    simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lower_keyword_ne,
      opOf_keyword, h4]

private theorem input_toList : ".input".toList = ['.', 'i', 'n', 'p', 'u', 't'] := rfl

private theorem cards_cardWords :
    ∀ {cs : List Card}, (∀ c ∈ cs, c.Printable) →
      cards ((cs.map fun c => [' '].intercalate (cardWords c)) ++
        [' '].intercalate [".end".toList] :: [[]]) = .ok cs
  | [], _ => by
    have h : words ([' '].intercalate [".end".toList]) = [".end".toList] := by decide
    simp only [List.map_nil, List.nil_append, cards, h]
    rfl
  | c :: cs, hcs => by
    have end_toList : ".end".toList = ['.', 'e', 'n', 'd'] := rfl
    have ih := cards_cardWords fun d hd => hcs d (List.mem_cons_of_mem _ hd)
    have hc := hcs c List.mem_cons_self
    rw [List.map_cons, List.cons_append, cards, words_line (isWord_cardWords hc)]
    rcases c with n | c | c
    · have hn : isName n = true := hc
      rw [ih]
      simp only [cardWords, input_toList, end_toList, List.head?_cons, lower, List.map_cons,
        List.map_nil]
      simp +decide [hn]
    all_goals
      obtain ⟨inst, ws, hw, hs, hd, hcard⟩ := instCard_cardWords hc (fun _ h => by cases h)
      rw [hw]
      simp only [beq_iff_eq, hs, hd, ↓reduceIte, hcard, ih]

private theorem lines_printCards {cs : List Card} (hcs : ∀ c ∈ cs, c.Printable) :
    lines (printCards cs) = [' '].intercalate [".title".toList, "netlist".toList] ::
      ((cs.map fun c => [' '].intercalate (cardWords c)) ++
        [' '].intercalate [".end".toList] :: [[]]) := by
  have h : printCards cs = ([' '].intercalate [".title".toList, "netlist".toList] ::
      ((cs.map fun c => [' '].intercalate (cardWords c)) ++
        [[' '].intercalate [".end".toList]])).flatMap (· ++ ['\n']) ++ [] := by
    simp [printCards, line, List.flatMap_append, List.flatMap_map]
  rw [h, lines_flatMap]
  · simp [lines, splitBy]
  · intro l hl
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | ⟨c, hc, rfl⟩ | rfl
    · exact newline_not_mem_line fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact isWord_lit (by simp) (by decide)
    · exact newline_not_mem_line (isWord_cardWords (hcs c hc))
    · exact newline_not_mem_line fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; exact isWord_lit (by simp) (by decide)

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

private theorem getD_mem {l : List (List Char)} {k : ℕ} (h : k < l.length) : l.getD k [] ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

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
    getD_mem hk
  have hidx {k : ℕ} (hk : k < P.netNames.length) :
      P.netNames.idxOf (netName P.netNames k) = k := by
    simp only [netName, List.getD_eq_getElem _ _ hk]
    exact hnd.idxOf_getElem k hk
  have hrmem {i : ℕ} (hi : i < P.netlist.regs) : P.regNames.getD i [] ∈ P.netNames :=
    List.mem_append_left _ (List.mem_append_right _ (getD_mem (by omega)))
  have hgmem {j : ℕ} (hj : j < P.netlist.gates.length) : P.gateNames.getD j [] ∈ P.netNames :=
    List.mem_append_right _ (getD_mem (by omega))
  -- the cards are printable
  have hprint : ∀ c ∈ toCards P, c.Printable := by
    intro c hc
    simp only [toCards, List.mem_append, List.mem_map, List.mem_range, Function.comp_apply] at hc
    rcases hc with (⟨n, hn, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩
    · exact hnames n (List.mem_append_left _ (List.mem_append_left _ hn))
    · exact ⟨hinst _ (List.mem_append_left _ (getD_mem (by omega))), hnames _ (hrmem hi),
        hnames _ (hname (hnextD i hi))⟩
    · refine ⟨hinst _ (List.mem_append_right _ (getD_mem (by omega))), hnames _ (hgmem hj),
        fun a ha => ?_, by simpa [gateCard] using (hgates j hj).1⟩
      simp only [gateCard, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact hnames _ (hname (hgateD j hj b hb))
  rw [print, parse_printCards hprint]
  -- the cards of each kind
  have hffs : flipFlopsOf (toCards P) = (List.range P.netlist.regs).map (flipFlopCard P) := by
    simp [flipFlopsOf, toCards, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hgs : gatesOf (toCards P) = (List.range P.netlist.gates.length).map (gateCard P) := by
    simp [gatesOf, toCards, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hinputs : inputsOf (toCards P) = P.inputNames := by
    simp [inputsOf, toCards, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hfi : ((List.range P.netlist.regs).map (flipFlopCard P)).map (·.inst) = P.regInsts := by
    rw [List.map_map, ← hri]; exact List.map_getD_range _ []
  have hfq : ((List.range P.netlist.regs).map (flipFlopCard P)).map (·.q) = P.regNames := by
    rw [List.map_map, ← hrn]; exact List.map_getD_range _ []
  have hgi' : ((List.range P.netlist.gates.length).map (gateCard P)).map (·.inst) =
      P.gateInsts := by
    rw [List.map_map, ← hgi]; exact List.map_getD_range _ []
  have hgo : ((List.range P.netlist.gates.length).map (gateCard P)).map (·.out) =
      P.gateNames := by
    rw [List.map_map, ← hgn]; exact List.map_getD_range _ []
  -- every pin is connected to a driven net
  have hdriven : ((((List.range P.netlist.regs).map (flipFlopCard P)).map (·.d) ++
      ((List.range P.netlist.gates.length).map (gateCard P)).flatMap (·.args)).find?
        (!P.netNames.contains ·)) = none := by
    rw [List.find?_eq_none]
    intro w hw
    have hmem : w ∈ P.netNames := by
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hw
      rcases hw with ⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, hw⟩
      · exact hname (hnextD i hi)
      · simp only [gateCard, List.mem_map] at hw
        obtain ⟨b, hb, rfl⟩ := hw
        exact hname (hgateD j hj b hb)
    simp [hmem]
  -- the gates are already sorted
  have hsorted := schedule_sorted ((List.range P.netlist.gates.length).map (gateCard P))
    (P.inputNames ++ P.regNames) (fun j hj a ha => by
      simp only [List.length_map, List.length_range] at hj
      simp only [List.getElem_map, List.getElem_range, gateCard, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have hb' := (hgates j hj).2 b hb
      rw [List.map_take, hgo]
      change (P.inputNames ++ P.regNames ++ P.gateNames).getD b [] ∈ _
      by_cases hb1 : b < (P.inputNames ++ P.regNames).length
      · rw [List.getD_append _ _ _ _ hb1]
        exact List.mem_append_left _ (getD_mem hb1)
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        refine List.mem_append_right _ ?_
        have hj' : b - (P.inputNames ++ P.regNames).length < (P.gateNames.take j).length := by
          simp only [List.length_append, List.length_take, hins, hrn] at hb1 ⊢; omega
        have hm := List.getElem_mem hj'
        rw [List.getElem_take] at hm
        rwa [List.getD_eq_getElem _ _ (by simp only [List.length_take] at hj'; omega)])
  have hnn : P.inputNames ++ P.regNames ++ P.gateNames = P.netNames := rfl
  simp only [resolve, hinputs, hffs, hgs, hfi, hgi', hfq, hgo, hnn,
    firstDup_eq_none hind, firstDup_eq_none hnd, hdriven, hsorted, toParsed]
  -- numbering the nets gives back the netlist
  have hnext' : ((List.range P.netlist.regs).map (flipFlopCard P)).map
      (P.netNames.idxOf ·.d) = P.netlist.next := by
    conv_rhs => rw [← List.map_getD_range P.netlist.next 0]
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    exact hidx (hnextD i hi)
  have hgates' : ((List.range P.netlist.gates.length).map (gateCard P)).map
      (fun c => (c.op, c.args.map P.netNames.idxOf)) = P.netlist.gates := by
    conv_rhs => rw [← List.map_getD_range P.netlist.gates (.not, [])]
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    simp only [List.mem_range] at hj
    simp only [Function.comp_apply, gateCard, List.map_map]
    refine Prod.ext rfl ?_
    conv_rhs => rw [← List.map_id (P.netlist.gates.getD j (.not, [])).2]
    exact List.map_congr_left fun b hb => hidx (hgateD j hj b hb)
  rw [hnext', hgates', hins]

end RoundTrip

end Cslib.Digital.Text
