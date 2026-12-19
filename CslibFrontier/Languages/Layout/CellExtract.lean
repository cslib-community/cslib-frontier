/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Layout.GdsFlatten
public import CslibFrontier.Languages.Digital.CellNetlist

/-!
# Cell netlists extracted from a layout, checked

The last step of a layout extraction: from the flattened shapes of a layout, the placements of
library cells in its top structure, and the pin shapes of each library cell, produce a cell
netlist (`Cslib.Digital.CellNetlist`) whose cells are wired by the nets of the layout.

An untrusted extractor proposes a certificate (`Cslib.Layout.Extraction`): a net label for every
flattened shape, the net of every pin of every placed cell, the nets of the primary inputs, and
an order of the combinational cells. The checker `Cslib.Layout.extract`

* flattens the top structure (`Cslib.Layout.Gds.flatten`) and requires the labelled shapes to be
  exactly the flattened shapes;
* places the pin shapes of each cell instance by the instance's transformation and labels them
  with the certificate's pin nets;
* checks the labels of shapes and pins together with the two checks of
  `Cslib.Layout.label_eq_iff_connected` (no short over any contact, no open over conducting
  contacts) for a layer stack `join`;
* numbers the nets driven by inputs, flip-flop outputs and cell outputs (each net driven once,
  every pin read is driven), and outputs the cell netlist, which must be well formed (its cells
  in topological order).

Its soundness is in terms of the geometry: a pin's net is exactly the set of shapes connected to
it (`Cslib.Layout.Extraction.label_eq_iff_connected_pin`), two pins share a net exactly when
their shapes are connected (`Cslib.Layout.Extraction.pins_label_eq_iff`), and two pins read the
same signal of the cell netlist exactly when their shapes are connected
(`Cslib.Layout.Extraction.signal_eq_iff`).

## Main definitions

* `Cslib.Layout.CellFunction`, `Cslib.Layout.LibCell`: library cells with pin shapes and their
  function (a Boolean expression of input pins, a flip-flop, or no logic).
* `Cslib.Layout.Extraction`, `Cslib.Layout.extract`: the certificate and the checker.

## Main results

* `Cslib.Layout.Extraction.label_eq_iff_connected_pin`,
  `Cslib.Layout.Extraction.pins_label_eq_iff`, `Cslib.Layout.Extraction.signal_eq_iff`.
-/

@[expose] public section

namespace Cslib.Layout

open Cslib.Digital

/-- What a library cell computes, on the positions of its pins. -/
inductive CellFunction where
  /-- A combinational cell: output pin `out` is `f` of the input pins `ins` (variable `k` of
  `f` is pin `ins[k]`). -/
  | comb (f : BoolExpr) (ins : List Nat) (out : Nat)
  /-- A D flip-flop with data pin `d` and output pin `q`. -/
  | dff (d q : Nat)
  /-- No logic (a filler, a tap, a decoupling cell). -/
  | passive
  deriving DecidableEq, Repr

/-- A library cell: the name of its structure, the shapes of each pin (in the cell's
coordinates) and its function. -/
structure LibCell where
  /-- The structure name. -/
  name : List UInt8
  /-- The shapes of each pin. -/
  pins : List (List LayerRect)
  /-- The function. -/
  fn : CellFunction
  deriving DecidableEq, Repr

/-- The certificate of an extraction, proposed by an untrusted extractor. -/
structure Extraction where
  /-- Every flattened shape of the top structure with its net, in the order of flattening. -/
  labels : List (LayerRect × Nat)
  /-- For each reference of the top structure, the net of each pin of its cell. -/
  pinNets : List (List Nat)
  /-- The nets of the primary inputs. -/
  inputs : List Nat
  /-- The positions (among the references of the top structure) of the combinational cells,
  in topological order. -/
  order : List Nat
  deriving DecidableEq, Repr

/-- The library cell of a structure name. -/
def libFind (lib : List LibCell) (name : List UInt8) : Option LibCell :=
  lib.find? (·.name == name)

/-- The references of the top structure. -/
def topRefs (cells : List Gds.Cell) (top : List UInt8) : List Gds.Ref :=
  ((Gds.findCell cells top).map (·.refs)).getD []

/-- The pin shapes of each reference, placed by its transformation (none for a structure that
is not a library cell). -/
def placedPins (lib : List LibCell) (refs : List Gds.Ref) : List (List (List LayerRect)) :=
  refs.map fun r => match libFind lib r.name with
    | some c => c.pins.map (·.map r.trans.shape)
    | none => []

/-- Pin shapes labelled with their nets. -/
def pinLabels (pins : List (List (List LayerRect))) (nets : List (List Nat)) :
    List (LayerRect × Nat) :=
  (List.zipWith (fun ps ns => (List.zipWith (fun ss n => ss.map (·, n)) ps ns).flatten)
    pins nets).flatten

/-- The no-short check as a Boolean, comparing every pair. -/
def noShortB {α : Type} (adj : α → α → Bool) (ls : List (α × Nat)) : Bool :=
  ls.all fun p => ls.all fun q => !adj p.1 q.1 || p.2 == q.2

/-- The Boolean no-short check is sound. -/
theorem noShort_of_noShortB {α : Type} {adj : α → α → Bool} {ls : List (α × Nat)}
    (h : noShortB adj ls = true) : NoShort adj ls := by
  intro p hp q hq hpq
  have := List.all_eq_true.1 (List.all_eq_true.1 h p hp) q hq
  simpa [hpq] using this

namespace Extraction

variable (join : Nat → Nat → Bool) (lib : List LibCell) (cells : List Gds.Cell)
  (top : List UInt8) (x : Extraction)

/-- All labelled shapes: the flattened shapes, then the placed pin shapes. -/
def labelled : List (LayerRect × Nat) :=
  x.labels ++ pinLabels (placedPins lib (topRefs cells top)) x.pinNets

/-- The net on pin `k` of reference `i`. -/
def net (i k : Nat) : Nat := (x.pinNets.getD i []).getD k 0

/-- The function of reference `i`. -/
def fnAt (i : Nat) : CellFunction :=
  match (topRefs cells top)[i]? with
  | some r => match libFind lib r.name with
    | some c => c.fn
    | none => .passive
  | none => .passive

/-- The positions of the flip-flops among the references. -/
def dffs : List Nat :=
  (List.range (topRefs cells top).length).filter fun i =>
    match fnAt lib cells top i with
    | .dff _ _ => true
    | _ => false

/-- The nets with a driver, in signal order: inputs, flip-flop outputs, cell outputs. -/
def driven : List Nat :=
  x.inputs ++ (dffs lib cells top).map (fun i => match fnAt lib cells top i with
      | .dff _ q => x.net i q
      | _ => 0) ++
    x.order.map fun i => match fnAt lib cells top i with
      | .comb _ _ o => x.net i o
      | _ => 0

/-- The signal number of a net: its position among the driven nets. -/
def signal (n : Nat) : Nat := (driven lib cells top x).idxOf n

/-- The extracted cell netlist. -/
def netlist : CellNetlist where
  inputs := x.inputs.length
  next := (dffs lib cells top).map fun i => match fnAt lib cells top i with
    | .dff d _ => signal lib cells top x (x.net i d)
    | _ => 0
  cells := x.order.map fun i => match fnAt lib cells top i with
    | .comb f ins _ => (f, ins.map fun k => signal lib cells top x (x.net i k))
    | _ => (.const false, [])

/-- The nets read by cells and flip-flops. -/
def readNets : List Nat :=
  ((List.range (topRefs cells top).length).map fun i => match fnAt lib cells top i with
    | .comb _ ins _ => ins.map (x.net i)
    | .dff d _ => [x.net i d]
    | .passive => []).flatten

end Extraction

/-- Fail with `msg` unless `b`. -/
def need (b : Bool) (msg : String) : Except String Unit := if b then .ok () else .error msg

/-- The combinational cells are listed in `order` once each, and nothing else is. -/
def Extraction.orderOk (lib : List LibCell) (cells : List Gds.Cell) (top : List UInt8)
    (x : Extraction) : Bool :=
  let isComb := fun i => match Extraction.fnAt lib cells top i with
    | .comb _ _ _ => true
    | _ => false
  decide x.order.Nodup && x.order.all isComb &&
    (List.range (topRefs cells top).length).all fun i => !isComb i || x.order.contains i

/-- **The checker**: the extracted cell netlist, if the certificate checks. -/
def extract (join : Nat → Nat → Bool) (lib : List LibCell) (cells : List Gds.Cell)
    (top : List UInt8) (x : Extraction) : Except String CellNetlist :=
  match Gds.flatten cells top with
  | .error e => .error e
  | .ok flat => do
    let pins := placedPins lib (topRefs cells top)
    let L := x.labelled lib cells top
    need (x.labels.map (·.1) == flat) "the labelled shapes are not the flattened shapes"
    need (pins.length == x.pinNets.length &&
        (List.zipWith (fun ps ns => ps.length == ns.length) pins x.pinNets).all id)
      "the pin nets do not match the pins"
    need (noShortB (LayerRect.contact join) L) "a short: shapes of two nets touch"
    need (connCheck (LayerRect.link join) [] L) "an open: a net is not connected"
    need (x.orderOk lib cells top) "the order does not list each combinational cell once"
    need (decide (x.driven lib cells top).Nodup) "a net has two drivers"
    need ((x.readNets lib cells top).all (x.driven lib cells top).contains)
      "a pin reads a net without a driver"
    need (x.netlist lib cells top).WellFormed "the cells are not in topological order"
    pure (x.netlist lib cells top)

private theorem need_ok {α : Type} {b : Bool} {msg : String} {f : Unit → Except String α}
    {c : α} (h : (need b msg >>= f) = .ok c) : b = true ∧ f () = .ok c := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

private theorem extract_ok {join : Nat → Nat → Bool} {lib : List LibCell}
    {cells : List Gds.Cell} {top : List UInt8} {x : Extraction} {C : CellNetlist}
    (h : extract join lib cells top x = .ok C) :
    noShortB (LayerRect.contact join) (x.labelled lib cells top) = true ∧
      connCheck (LayerRect.link join) [] (x.labelled lib cells top) = true ∧
      (x.netlist lib cells top).WellFormed = true ∧ C = x.netlist lib cells top := by
  unfold extract at h
  split at h
  · cases h
  · obtain ⟨-, h⟩ := need_ok h
    obtain ⟨-, h⟩ := need_ok h
    obtain ⟨h3, h⟩ := need_ok h
    obtain ⟨h4, h⟩ := need_ok h
    obtain ⟨-, h⟩ := need_ok h
    obtain ⟨-, h⟩ := need_ok h
    obtain ⟨-, h⟩ := need_ok h
    obtain ⟨h8, h⟩ := need_ok h
    exact ⟨h3, h4, h8, (Except.ok.inj h).symm⟩

namespace Extraction

variable {join : Nat → Nat → Bool} {lib : List LibCell} {cells : List Gds.Cell}
  {top : List UInt8} {x : Extraction} {C : CellNetlist}

private theorem checks_of_extract (h : extract join lib cells top x = .ok C) :
    NoShort (LayerRect.contact join) (x.labelled lib cells top) ∧
      connCheck (LayerRect.link join) [] (x.labelled lib cells top) = true :=
  ⟨noShort_of_noShortB (extract_ok h).1, (extract_ok h).2.1⟩

/-- **A pin's net is the set of shapes connected to it**: a shape or pin shape carries the net of
a pin shape exactly when a chain of conducting contacts joins them. -/
theorem label_eq_iff_connected_pin (h : extract join lib cells top x = .ok C)
    {p q : LayerRect × Nat}
    (hp : p ∈ pinLabels (placedPins lib (topRefs cells top)) x.pinNets)
    (hq : q ∈ x.labelled lib cells top) :
    q.2 = p.2 ↔
      Relation.ReflTransGen (Linked (LayerRect.link join) (x.labelled lib cells top)) p q := by
  obtain ⟨hs, hc⟩ := checks_of_extract h
  rw [eq_comm]
  exact Cslib.Layout.label_eq_iff_connected (fun _ _ => LayerRect.contact_of_link) hs hc
    (List.mem_append_right _ hp) hq

/-- **Two pins share a net exactly when their shapes are connected.** -/
theorem pins_label_eq_iff (h : extract join lib cells top x = .ok C) {p q : LayerRect × Nat}
    (hp : p ∈ pinLabels (placedPins lib (topRefs cells top)) x.pinNets)
    (hq : q ∈ pinLabels (placedPins lib (topRefs cells top)) x.pinNets) :
    p.2 = q.2 ↔
      Relation.ReflTransGen (Linked (LayerRect.link join) (x.labelled lib cells top)) p q := by
  rw [eq_comm]
  exact label_eq_iff_connected_pin h hp (List.mem_append_right _ hq)

private theorem idxOf_eq_iff {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) :
    l.idxOf a = l.idxOf b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have ha' := List.idxOf_lt_length_iff.2 ha
  have hb' := List.idxOf_lt_length_iff.2 hb
  rw [← List.getElem_idxOf ha', ← List.getElem_idxOf hb']
  simp only [h]

/-- **Two pins read the same signal exactly when their shapes are connected**: the signal
numbers of the extracted netlist identify driven nets, and nets are the connected components. -/
theorem signal_eq_iff (h : extract join lib cells top x = .ok C) {p q : LayerRect × Nat}
    (hp : p ∈ pinLabels (placedPins lib (topRefs cells top)) x.pinNets)
    (hq : q ∈ pinLabels (placedPins lib (topRefs cells top)) x.pinNets)
    (hpd : p.2 ∈ x.driven lib cells top) (hqd : q.2 ∈ x.driven lib cells top) :
    x.signal lib cells top p.2 = x.signal lib cells top q.2 ↔
      Relation.ReflTransGen (Linked (LayerRect.link join) (x.labelled lib cells top)) p q := by
  rw [signal, signal, idxOf_eq_iff hpd hqd]
  exact pins_label_eq_iff h hp hq

/-- The checked netlist is the extracted netlist, and it is well formed. -/
theorem netlist_of_extract (h : extract join lib cells top x = .ok C) :
    C = x.netlist lib cells top ∧ C.WellFormed = true :=
  ⟨(extract_ok h).2.2.2, (extract_ok h).2.2.2 ▸ (extract_ok h).2.2.1⟩

end Extraction

/-! ### Example: two inverters, from bytes to a cell netlist -/

section Example

/-- The bytes of a layout with two structures. `INV` has two pin rectangles on layer 1:
`A` at `[0, 2] × [0, 2]` and `Y` at `[8, 10] × [0, 2]`. `TOP` places `INV` at the origin and,
mirrored, at `(30, 2)`, and wires them on layer 1 with three paths of width 2: input to the first
`A`, first `Y` to second `A`, second `Y` out, where a via (layer 2) joins a layer-3 rectangle. -/
private def invBytes : List UInt8 :=
  [0, 6, 0, 2, 2, 88, 0, 28, 1, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 2, 6, 76, 73, 66, 0, 0, 20, 3, 5, 62, 65,
    137, 55, 75, 198, 167, 240, 57, 68, 184, 47, 160, 155, 90, 84, 0, 28,
    5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 6, 73, 78,
    86, 0, 0, 4, 8, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2,
    0, 0, 0, 44, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0,
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
    17, 0, 0, 4, 8, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2,
    0, 0, 0, 44, 16, 3, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0,
    0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 2, 0, 0,
    0, 8, 0, 0, 0, 2, 0, 0, 0, 8, 0, 0, 0, 0, 0, 4,
    17, 0, 0, 4, 7, 0, 0, 28, 5, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 6, 6, 84, 79, 80, 0, 0, 4, 10, 0, 0, 8,
    18, 6, 73, 78, 86, 0, 0, 12, 16, 3, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 4, 17, 0, 0, 4, 10, 0, 0, 8, 18, 6, 73, 78,
    86, 0, 0, 6, 26, 1, 128, 0, 0, 12, 16, 3, 0, 0, 0, 30,
    0, 0, 0, 2, 0, 4, 17, 0, 0, 4, 9, 0, 0, 6, 13, 2,
    0, 1, 0, 6, 14, 2, 0, 0, 0, 6, 33, 2, 0, 0, 0, 8,
    15, 3, 0, 0, 0, 2, 0, 20, 16, 3, 255, 255, 255, 246, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 17, 0, 0, 4,
    9, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2, 0, 0, 0, 6,
    33, 2, 0, 0, 0, 8, 15, 3, 0, 0, 0, 2, 0, 20, 16, 3,
    0, 0, 0, 10, 0, 0, 0, 1, 0, 0, 0, 30, 0, 0, 0, 1,
    0, 4, 17, 0, 0, 4, 9, 0, 0, 6, 13, 2, 0, 1, 0, 6,
    14, 2, 0, 0, 0, 6, 33, 2, 0, 0, 0, 8, 15, 3, 0, 0,
    0, 2, 0, 20, 16, 3, 0, 0, 0, 40, 0, 0, 0, 1, 0, 0,
    0, 50, 0, 0, 0, 1, 0, 4, 17, 0, 0, 4, 8, 0, 0, 6,
    13, 2, 0, 2, 0, 6, 14, 2, 0, 0, 0, 44, 16, 3, 0, 0,
    0, 46, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0,
    0, 48, 0, 0, 0, 2, 0, 0, 0, 46, 0, 0, 0, 2, 0, 0,
    0, 46, 0, 0, 0, 0, 0, 4, 17, 0, 0, 4, 8, 0, 0, 6,
    13, 2, 0, 3, 0, 6, 14, 2, 0, 0, 0, 44, 16, 3, 0, 0,
    0, 46, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0,
    0, 48, 0, 0, 0, 10, 0, 0, 0, 46, 0, 0, 0, 10, 0, 0,
    0, 46, 0, 0, 0, 0, 0, 4, 17, 0, 0, 4, 7, 0, 0, 4,
    4, 0]

/-- Layers 1 and 3 conduct; layer 2 is the cut between them. -/
private def join (a b : Nat) : Bool :=
  let m1 := Gds.layerKey 1 0; let v := Gds.layerKey 2 0; let m2 := Gds.layerKey 3 0
  a == b || (a == v && (b == m1 || b == m2)) || (b == v && (a == m1 || a == m2))

/-- The inverter: pin `0` is `A`, pin `1` is `Y`, and `Y = ¬A`. -/
private def lib : List LibCell :=
  [⟨[0x49, 0x4E, 0x56], [[(Gds.layerKey 1 0, ⟨0, 0, 2, 2⟩)], [(Gds.layerKey 1 0, ⟨8, 0, 10, 2⟩)]],
    .comb (.not (.var 0)) [0] 1⟩]

private def m1 (x0 y0 x1 y1 : Int) : LayerRect := (Gds.layerKey 1 0, ⟨x0, y0, x1, y1⟩)

/-- The extractor's certificate: nets `0` (input), `1` (between the inverters), `2` (output). -/
private def cert : Extraction where
  labels := [(m1 (-10) 0 0 2, 0), (m1 10 0 30 2, 1), (m1 40 0 50 2, 2),
    ((Gds.layerKey 2 0, ⟨46, 0, 48, 2⟩), 2), ((Gds.layerKey 3 0, ⟨46, 0, 48, 10⟩), 2),
    (m1 0 0 2 2, 0), (m1 8 0 10 2, 1), (m1 30 0 32 2, 1), (m1 38 0 40 2, 2)]
  pinNets := [[0, 1], [1, 2]]
  inputs := [0]
  order := [0, 1]

/-- The two inverters in a chain: signal `0` is the input, `1` and `2` the inverter outputs. -/
private def invChain : CellNetlist := ⟨1, [], [(.not (.var 0), [0]), (.not (.var 0), [1])]⟩

/-- **End to end**: the bytes read as records, decode to a library, and the certificate checks
against its top structure, giving the hand-written netlist. -/
private example :
    ((Gds.read invBytes).bind fun rs => (Gds.decode rs).toOption.bind fun l =>
        (extract join lib l.cells [0x54, 0x4F, 0x50] cert).toOption) = some invChain := by
  decide +kernel

/-- Labelling the middle wire with the output net is rejected (it touches shapes of net `1`). -/
private example :
    ((Gds.read invBytes).bind fun rs => (Gds.decode rs).toOption.bind fun l =>
        (extract join lib l.cells [0x54, 0x4F, 0x50]
          { cert with labels := cert.labels.set 1 (m1 10 0 30 2, 2) }).toOption) = none := by
  decide +kernel

end Example

end Cslib.Layout
