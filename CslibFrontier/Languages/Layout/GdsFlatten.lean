/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Layout.GdsRecord
public import CslibFrontier.Languages.Layout.ShapeNets

/-!
# GDSII structures and hierarchy flattening

A GDSII library is a list of *structures* (cells). A structure holds shapes on layers and
references to other structures, each placed by a transformation: a mirror in the x-axis, a
rotation, a translation (and a magnification, which this file only accepts when it is `1`).
Flattening a structure replaces every reference by the transformed shapes of the referenced
structure, recursively.

This file reads structures from the records of `Cslib.Layout.Gds.read` and flattens them, with
exact integer arithmetic.

* **Transformations** (`Cslib.Layout.Trans`): a mirror, a number of quarter turns and an integer
  offset, acting on points (`Cslib.Layout.Trans.point`) and on rectangles
  (`Cslib.Layout.Trans.rect`). The image of a rectangle is exactly the image of its points
  (`Cslib.Layout.Trans.mem_rect_iff`), and composition of transformations is composition of
  the maps (`Cslib.Layout.Trans.rect_comp`).
* **Decoding** (`Cslib.Layout.Gds.decode`): a check of the record grammar that keeps what
  flattening needs. A `BOUNDARY` must be a rectangle; a `PATH` must have axis-parallel segments,
  an even positive width and path type 0, 2 or 4, and becomes one rectangle per segment; an
  `SREF` or `AREF` must have magnification `1`, an angle that is a multiple of 90 degrees and no
  absolute flags, and an `AREF` becomes one reference per array element. `TEXT` elements do not
  carry geometry and are skipped. Every other record or field is rejected with an error message.
* **Flattening** (`Cslib.Layout.Gds.flatten`): the structures are processed in the order of the
  library, each computed once from the flattened structures before it; a reference to a
  structure that is not defined earlier is rejected, which also rules out cycles.

The meaning of flattening is the recursive denotation `Cslib.Layout.Gds.denote`: the shapes of
a structure placed by `t` are its own shapes transformed by `t`, followed by the denotations of
its references, placed by `t` composed with the reference's transformation, to a recursion
depth bounded by fuel. Flattening computes it (`Cslib.Layout.Gds.denote_of_flatten`): for every
fuel at least the number of structures, the denotation is the flattened list, so it does not
depend on the bound.

## Main definitions

* `Cslib.Layout.Trans`, `Cslib.Layout.Trans.comp`: transformations and their composition.
* `Cslib.Layout.Gds.Cell`, `Cslib.Layout.Gds.Library`, `Cslib.Layout.Gds.decode`.
* `Cslib.Layout.Gds.denote`, `Cslib.Layout.Gds.flatten`.

## Main results

* `Cslib.Layout.Trans.mem_rect_iff`: the transformed rectangle is the image of the rectangle.
* `Cslib.Layout.Trans.rect_comp`: transforming by a composition transforms twice.
* `Cslib.Layout.Gds.denote_of_flatten`: flattening computes the denotation.
-/

@[expose] public section

namespace Cslib.Layout

/-! ### The dihedral part of a transformation -/

section D4

variable {α : Type} (R M : α → α)

/-- Mirror (if `m`), then `k` quarter turns, for a quarter turn `R` and a mirror `M`. -/
def d4 (m : Bool) (k : Nat) (x : α) : α := R^[k % 4] (if m then M x else x)

variable {R M}

private theorem iterate_mod_four (hR : ∀ x, R^[4] x = x) (n : Nat) (x : α) :
    R^[n] x = R^[n % 4] x := by
  have h4 : R^[4] = id := funext hR
  conv_lhs => rw [← Nat.mod_add_div n 4, Function.iterate_add_apply, Function.iterate_mul, h4,
    Function.iterate_id]
  rfl

private theorem mirror_iterate (hMR : ∀ x, M (R x) = R^[3] (M x)) (k : Nat) (x : α) :
    M (R^[k] x) = R^[3 * k] (M x) := by
  rw [Function.iterate_mul]
  exact (Function.Semiconj.iterate_right (f := M) (ga := R) (gb := R^[3]) hMR k) x

/-- Composition in the dihedral group of the square. -/
theorem d4_d4 (hR : ∀ x, R^[4] x = x) (hM : ∀ x, M (M x) = x)
    (hMR : ∀ x, M (R x) = R^[3] (M x)) (m n : Bool) (k j : Nat) (x : α) :
    d4 R M m k (d4 R M n j x) =
      d4 R M (m ^^ n) ((k + (if m then 3 else 1) * j) % 4) x := by
  have hit : ∀ a b (y : α), a % 4 = b % 4 → R^[a] y = R^[b] y := fun a b y h => by
    rw [iterate_mod_four hR a, h, ← iterate_mod_four hR b]
  simp only [d4, Nat.mod_mod]
  cases m <;> cases n <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, Nat.one_mul, mirror_iterate hMR, hM] <;>
    rw [← Function.iterate_add_apply] <;> exact hit _ _ _ (by omega)

/-- The dihedral part commutes with translations, transforming the offset. -/
theorem d4_shift {β : Type} {R' M' : β → β} {sh : β → α → α}
    (hR : ∀ d x, R (sh d x) = sh (R' d) (R x)) (hM : ∀ d x, M (sh d x) = sh (M' d) (M x))
    (m : Bool) (k : Nat) (d : β) (x : α) :
    d4 R M m k (sh d x) = sh (d4 R' M' m k d) (d4 R M m k x) := by
  have hit : ∀ n (d : β) (x : α), R^[n] (sh d x) = sh (R'^[n] d) (R^[n] x) := by
    intro n
    induction n with
    | zero => intro d x; rfl
    | succ n ih => intro d x; simp only [Function.iterate_succ_apply, hR, ih]
  unfold d4
  cases m
  · exact hit _ d x
  · simp only [ite_true, hM, hit]

/-- A relation preserved by the quarter turn and the mirror is preserved by every element. -/
theorem d4_rel {β : Type} {R' M' : β → β} {P : α → β → Prop}
    (hR : ∀ x y, P (R x) (R' y) ↔ P x y) (hM : ∀ x y, P (M x) (M' y) ↔ P x y)
    (m : Bool) (k : Nat) (x : α) (y : β) :
    P (d4 R M m k x) (d4 R' M' m k y) ↔ P x y := by
  have hit : ∀ n (x : α) (y : β), P (R^[n] x) (R'^[n] y) ↔ P x y := by
    intro n
    induction n with
    | zero => intro x y; rfl
    | succ n ih => intro x y; simp only [Function.iterate_succ_apply, ih, hR]
  unfold d4
  cases m
  · exact hit _ x y
  · simp only [ite_true, hit, hM]

end D4

/-! ### Points and rectangles -/

/-- A point turned a quarter turn counterclockwise about the origin. -/
def rot90Pt (p : Int × Int) : Int × Int := (-p.2, p.1)

/-- A point mirrored in the x-axis. -/
def flipPt (p : Int × Int) : Int × Int := (p.1, -p.2)

/-- A point translated by `d`. -/
def shiftPt (d p : Int × Int) : Int × Int := (p.1 + d.1, p.2 + d.2)

namespace Rect

/-- The point `p` lies in the closed rectangle `r`. -/
def Mem (r : Rect) (p : Int × Int) : Prop := r.x0 ≤ p.1 ∧ p.1 ≤ r.x1 ∧ r.y0 ≤ p.2 ∧ p.2 ≤ r.y1

/-- A rectangle turned a quarter turn counterclockwise about the origin. -/
def rot90 (r : Rect) : Rect := ⟨-r.y1, r.x0, -r.y0, r.x1⟩

/-- A rectangle mirrored in the x-axis. -/
def flip (r : Rect) : Rect := ⟨r.x0, -r.y1, r.x1, -r.y0⟩

/-- A rectangle translated by `d`. -/
def shift (d : Int × Int) (r : Rect) : Rect := ⟨r.x0 + d.1, r.y0 + d.2, r.x1 + d.1, r.y1 + d.2⟩

end Rect

/-- A transformation of the plane as in a GDSII reference: mirror in the x-axis (if `mirror`),
then `rot` quarter turns counterclockwise, then translate by `off`. -/
structure Trans where
  /-- Mirror in the x-axis first. -/
  mirror : Bool
  /-- Quarter turns counterclockwise (taken modulo 4). -/
  rot : Nat
  /-- The translation, applied last. -/
  off : Int × Int
  deriving DecidableEq, Repr

namespace Trans

/-- The identity. -/
protected def id : Trans := ⟨false, 0, (0, 0)⟩

/-- The image of a point. -/
def point (t : Trans) (p : Int × Int) : Int × Int :=
  shiftPt t.off (d4 rot90Pt flipPt t.mirror t.rot p)

/-- The image of a rectangle. -/
def rect (t : Trans) (r : Rect) : Rect := (d4 Rect.rot90 Rect.flip t.mirror t.rot r).shift t.off

/-- The image of a shape on a layer: the layer is kept. -/
def shape (t : Trans) (s : LayerRect) : LayerRect := (s.1, t.rect s.2)

/-- `o.comp i` first applies `i`, then `o`. -/
def comp (o i : Trans) : Trans where
  mirror := o.mirror ^^ i.mirror
  rot := (o.rot + (if o.mirror then 3 else 1) * i.rot) % 4
  off := o.point i.off

private theorem rot90_four (r : Rect) : Rect.rot90^[4] r = r := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Rect.rot90, Int.neg_neg]

private theorem flip_flip (r : Rect) : r.flip.flip = r := by simp [Rect.flip]

private theorem flip_rot90 (r : Rect) : r.rot90.flip = Rect.rot90^[3] r.flip := by
  simp [Function.iterate_succ_apply, Rect.rot90, Rect.flip]

private theorem rot90Pt_four (p : Int × Int) : rot90Pt^[4] p = p := by
  simp [Function.iterate_succ_apply, rot90Pt]

private theorem flipPt_flipPt (p : Int × Int) : flipPt (flipPt p) = p := by simp [flipPt]

private theorem flipPt_rot90Pt (p : Int × Int) : flipPt (rot90Pt p) = rot90Pt^[3] (flipPt p) := by
  simp [Function.iterate_succ_apply, rot90Pt, flipPt]

private theorem rot90_shift (d : Int × Int) (r : Rect) :
    (r.shift d).rot90 = (r.rot90).shift (rot90Pt d) := by
  simp only [Rect.rot90, Rect.shift, rot90Pt, Rect.mk.injEq]
  and_intros <;> first | trivial | omega

private theorem flip_shift (d : Int × Int) (r : Rect) :
    (r.shift d).flip = (r.flip).shift (flipPt d) := by
  simp only [Rect.flip, Rect.shift, flipPt, Rect.mk.injEq]
  and_intros <;> first | trivial | omega

private theorem rot90Pt_shiftPt (d p : Int × Int) :
    rot90Pt (shiftPt d p) = shiftPt (rot90Pt d) (rot90Pt p) := by
  simp only [rot90Pt, shiftPt, Prod.mk.injEq]
  and_intros <;> first | trivial | omega

private theorem flipPt_shiftPt (d p : Int × Int) :
    flipPt (shiftPt d p) = shiftPt (flipPt d) (flipPt p) := by
  simp only [flipPt, shiftPt, Prod.mk.injEq]
  and_intros <;> first | trivial | omega

/-- **Composition**: transforming by `o.comp i` is transforming by `i`, then by `o`. -/
theorem rect_comp (o i : Trans) (r : Rect) : (o.comp i).rect r = o.rect (i.rect r) := by
  simp only [rect, comp]
  rw [d4_shift (fun d x => rot90_shift d x) (fun d x => flip_shift d x),
    d4_d4 rot90_four flip_flip flip_rot90]
  simp only [Rect.shift, point, shiftPt, d4, Rect.mk.injEq]
  omega

/-- Composition on points. -/
theorem point_comp (o i : Trans) (p : Int × Int) : (o.comp i).point p = o.point (i.point p) := by
  simp only [point, comp]
  rw [d4_shift (fun d x => rot90Pt_shiftPt d x) (fun d x => flipPt_shiftPt d x),
    d4_d4 rot90Pt_four flipPt_flipPt flipPt_rot90Pt]
  simp only [shiftPt, d4, Prod.mk.injEq]
  omega

/-- The identity transformation fixes rectangles. -/
theorem rect_id (r : Rect) : Trans.id.rect r = r := by
  simp [Trans.id, rect, d4, Rect.shift]

/-- The identity transformation fixes shapes. -/
theorem shape_id (s : LayerRect) : Trans.id.shape s = s := by
  simp [shape, rect_id]

/-- Composition on shapes. -/
theorem shape_comp (o i : Trans) (s : LayerRect) :
    (o.comp i).shape s = o.shape (i.shape s) := by
  simp [shape, rect_comp]

/-- Composing with the identity does not change the action on shapes. -/
theorem shape_id_comp (t : Trans) (s : LayerRect) : (Trans.id.comp t).shape s = t.shape s := by
  rw [shape_comp, shape_id]

/-- A point lies in a rectangle exactly when its image lies in the image. -/
theorem mem_rect (t : Trans) (r : Rect) (p : Int × Int) :
    (t.rect r).Mem (t.point p) ↔ r.Mem p := by
  have hR : ∀ (r : Rect) p, r.rot90.Mem (rot90Pt p) ↔ r.Mem p := by
    intro r p; simp only [Rect.Mem, Rect.rot90, rot90Pt]; omega
  have hM : ∀ (r : Rect) p, r.flip.Mem (flipPt p) ↔ r.Mem p := by
    intro r p; simp only [Rect.Mem, Rect.flip, flipPt]; omega
  have hS : ∀ (r : Rect) p, (r.shift t.off).Mem (shiftPt t.off p) ↔ r.Mem p := by
    intro r p; simp only [Rect.Mem, Rect.shift, shiftPt]; omega
  simp only [rect, point]
  rw [hS]
  exact d4_rel (P := fun r p => Rect.Mem r p) hR hM t.mirror t.rot r p

/-- Every point is the image of a point. -/
theorem point_surjective (t : Trans) : Function.Surjective t.point := by
  have hR : Function.Surjective rot90Pt := fun p => ⟨(p.2, -p.1), by simp [rot90Pt]⟩
  have hM : Function.Surjective flipPt := fun p => ⟨(p.1, -p.2), by simp [flipPt]⟩
  have hS : Function.Surjective (shiftPt t.off) :=
    fun p => ⟨(p.1 - t.off.1, p.2 - t.off.2), by simp [shiftPt]⟩
  have hD : Function.Surjective (d4 rot90Pt flipPt t.mirror t.rot) := by
    unfold d4
    cases t.mirror
    · exact hR.iterate _
    · exact (hR.iterate _).comp hM
  exact hS.comp hD

/-- **The image of a rectangle** is the set of images of its points. -/
theorem mem_rect_iff (t : Trans) (r : Rect) (q : Int × Int) :
    (t.rect r).Mem q ↔ ∃ p, r.Mem p ∧ t.point p = q := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := t.point_surjective q
    exact ⟨p, (t.mem_rect r p).1 h, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (t.mem_rect r p).2 hp

end Trans

namespace Gds

/-! ### Structures -/

/-- A reference to the structure `name`, placed by `trans`. -/
structure Ref where
  /-- The name of the referenced structure. -/
  name : List UInt8
  /-- The placement. -/
  trans : Trans
  deriving DecidableEq, Repr

/-- A structure: its name, its shapes (layer and rectangle) and its references. -/
structure Cell where
  /-- The structure name (without padding). -/
  name : List UInt8
  /-- The shapes, in the structure's coordinates. -/
  shapes : List LayerRect
  /-- The references to other structures. -/
  refs : List Ref
  deriving DecidableEq, Repr

/-- A library: the data of its `UNITS` record (two 8-byte reals, kept as bytes) and its
structures in the order of the stream. -/
structure Library where
  /-- The 16 data bytes of the `UNITS` record. -/
  units : List UInt8
  /-- The structures. -/
  cells : List Cell
  deriving DecidableEq, Repr

/-- The layer number of the layer `layer` and data type `datatype`: `layer * 65536 + datatype`,
so that each pair is its own layer for the connectivity checks. -/
def layerKey (layer datatype : Nat) : Nat := layer * 65536 + datatype

/-! ### Decoding elements -/

/-- The fields of an element read so far (record type of the element and the optional
fields). -/
structure ElemFields where
  /-- The record type that opened the element (`BOUNDARY`, `PATH`, `SREF`, `AREF`, `TEXT`). -/
  kind : Nat
  /-- `LAYER`. -/
  layer : Option Nat := none
  /-- `DATATYPE`. -/
  datatype : Option Nat := none
  /-- `WIDTH`. -/
  width : Option Int := none
  /-- `PATHTYPE`. -/
  pathtype : Option Int := none
  /-- `BGNEXTN`. -/
  bgnextn : Option Int := none
  /-- `ENDEXTN`. -/
  endextn : Option Int := none
  /-- `SNAME`. -/
  sname : Option (List UInt8) := none
  /-- `STRANS` (two bytes of flags). -/
  strans : Option (List UInt8) := none
  /-- `MAG` (an 8-byte real, as bytes). -/
  mag : Option (List UInt8) := none
  /-- `ANGLE` (an 8-byte real, as bytes). -/
  angle : Option (List UInt8) := none
  /-- `COLROW`. -/
  colrow : Option (List Int) := none
  /-- `XY`. -/
  xy : Option (List (Int × Int)) := none
  deriving Repr

/-- A name without its trailing zero padding. -/
def stripName (bs : List UInt8) : List UInt8 := (bs.reverse.dropWhile (· == 0)).reverse

/-- Set a field that must not have been set before. -/
def setOnce {β : Type} (what : String) : Option β → β → Except String (Option β)
  | none, v => .ok (some v)
  | some _, _ => .error s!"repeated {what}"

/-- The only 2-byte integer of a data field. -/
def oneInt16 (what : String) (data : List UInt8) : Except String Int :=
  match int16s data with
  | some [z] => .ok z
  | _ => .error s!"{what}: expected one 2-byte integer"

/-- The only 4-byte integer of a data field. -/
def oneInt32 (what : String) (data : List UInt8) : Except String Int :=
  match int32s data with
  | some [z] => .ok z
  | _ => .error s!"{what}: expected one 4-byte integer"

/-- A non-negative 2-byte integer. -/
def natInt16 (what : String) (data : List UInt8) : Except String Nat := do
  let z ← oneInt16 what data
  if 0 ≤ z then pure z.toNat else .error s!"{what}: negative"

/-- The record types allowed inside an element of each kind (`TEXT` fields are skipped). -/
def fieldAllowed (kind rt : Nat) : Bool :=
  match kind with
  | 0x08 => [0x0D, 0x0E, 0x10].contains rt
  | 0x09 => [0x0D, 0x0E, 0x21, 0x0F, 0x30, 0x31, 0x10].contains rt
  | 0x0A => [0x12, 0x1A, 0x1B, 0x1C, 0x10].contains rt
  | 0x0B => [0x12, 0x1A, 0x1B, 0x1C, 0x13, 0x10].contains rt
  | 0x0C => [0x0D, 0x16, 0x17, 0x1A, 0x1B, 0x1C, 0x10, 0x19, 0x0F, 0x21].contains rt
  | _ => false

/-- Read one field record of an element. -/
def addField (e : ElemFields) (r : Record) : Except String ElemFields := do
  let rt := r.rtype.toNat
  if !fieldAllowed e.kind rt then
    throw s!"record type {rt} not allowed in element {e.kind}"
  if e.kind == 0x0C then return e
  match rt with
  | 0x0D => return { e with layer := ← setOnce "LAYER" e.layer (← natInt16 "LAYER" r.data) }
  | 0x0E =>
    return { e with datatype := ← setOnce "DATATYPE" e.datatype (← natInt16 "DATATYPE" r.data) }
  | 0x0F => return { e with width := ← setOnce "WIDTH" e.width (← oneInt32 "WIDTH" r.data) }
  | 0x21 =>
    return { e with pathtype := ← setOnce "PATHTYPE" e.pathtype (← oneInt16 "PATHTYPE" r.data) }
  | 0x30 =>
    return { e with bgnextn := ← setOnce "BGNEXTN" e.bgnextn (← oneInt32 "BGNEXTN" r.data) }
  | 0x31 =>
    return { e with endextn := ← setOnce "ENDEXTN" e.endextn (← oneInt32 "ENDEXTN" r.data) }
  | 0x12 => return { e with sname := ← setOnce "SNAME" e.sname (stripName r.data) }
  | 0x1A => return { e with strans := ← setOnce "STRANS" e.strans r.data }
  | 0x1B => return { e with mag := ← setOnce "MAG" e.mag r.data }
  | 0x1C => return { e with angle := ← setOnce "ANGLE" e.angle r.data }
  | 0x13 =>
    match int16s r.data with
    | some cr => return { e with colrow := ← setOnce "COLROW" e.colrow cr }
    | none => throw "COLROW: expected 2-byte integers"
  | 0x10 =>
    match points r.data with
    | some ps => return { e with xy := ← setOnce "XY" e.xy ps }
    | none => throw "XY: expected pairs of 4-byte integers"
  | _ => throw s!"record type {rt} not allowed in an element"

/-- The rectangle of a closed polygon of five points (the first repeated last) whose edges
alternate between horizontal and vertical and that has positive width and height. -/
def rectOfPolygon : List (Int × Int) → Option Rect
  | [p0, p1, p2, p3, p4] =>
    if p4 = p0 ∧ p0.1 ≠ p2.1 ∧ p0.2 ≠ p2.2 ∧
        ((p1.1 = p2.1 ∧ p1.2 = p0.2 ∧ p3.1 = p0.1 ∧ p3.2 = p2.2) ∨
          (p1.1 = p0.1 ∧ p1.2 = p2.2 ∧ p3.1 = p2.1 ∧ p3.2 = p0.2)) then
      some ⟨min p0.1 p2.1, min p0.2 p2.2, max p0.1 p2.1, max p0.2 p2.2⟩
    else none
  | _ => none

/-- The rectangle of a path segment from `a` to `b` of half-width `h`, extended by `ea` beyond
`a` and by `eb` beyond `b`; the segment must be horizontal or vertical and not a point. -/
def segRect (h ea eb : Int) (a b : Int × Int) : Option Rect :=
  if a.2 = b.2 ∧ a.1 < b.1 then some ⟨a.1 - ea, a.2 - h, b.1 + eb, a.2 + h⟩
  else if a.2 = b.2 ∧ b.1 < a.1 then some ⟨b.1 - eb, a.2 - h, a.1 + ea, a.2 + h⟩
  else if a.1 = b.1 ∧ a.2 < b.2 then some ⟨a.1 - h, a.2 - ea, a.1 + h, b.2 + eb⟩
  else if a.1 = b.1 ∧ b.2 < a.2 then some ⟨a.1 - h, b.2 - eb, a.1 + h, a.2 + ea⟩
  else none

/-- Two consecutive segments `a → b → c` turn back on themselves. -/
def reverses (a b c : Int × Int) : Bool :=
  decide ((b.1 - a.1) * (c.1 - b.1) < 0 ∨ (b.2 - a.2) * (c.2 - b.2) < 0)

/-- The rectangles of a path through `ps` of half-width `h`, extended by `e0` at its start and
`e1` at its end; at an inner vertex each segment is extended by the half-width, which covers
the corner square of a right-angle turn. `first` says whether the first segment starts the
path. -/
def pathRects (h e0 e1 : Int) : Bool → List (Int × Int) → Option (List Rect)
  | first, a :: b :: rest =>
    let ea := if first then e0 else h
    match rest with
    | [] => (segRect h ea e1 a b).map ([·])
    | c :: _ =>
      if reverses a b c then none
      else do
        let r ← segRect h ea h a b
        let rs ← pathRects h e0 e1 false (b :: rest)
        pure (r :: rs)
  | _, _ => none

/-- The 8-byte reals accepted as an angle: `0`, `90`, `180`, `270` degrees, as quarter turns. -/
def quarterTurns (bs : List UInt8) : Option Nat :=
  if bs = [0, 0, 0, 0, 0, 0, 0, 0] then some 0
  else if bs = [0x42, 0x5A, 0, 0, 0, 0, 0, 0] then some 1
  else if bs = [0x42, 0xB4, 0, 0, 0, 0, 0, 0] then some 2
  else if bs = [0x43, 0x10, 0xE0, 0, 0, 0, 0, 0] then some 3
  else none

/-- The transformation of a reference at `origin`, from its `STRANS`, `MAG` and `ANGLE`
fields: only the mirror flag may be set, the magnification must be `1` and the angle a
multiple of 90 degrees. -/
def refTrans (e : ElemFields) (origin : Int × Int) : Except String Trans := do
  let mirror ← match e.strans with
    | none => pure false
    | some [0x80, 0] => pure true
    | some [0, 0] => pure false
    | some _ => throw "STRANS: only the mirror flag is supported"
  match e.mag with
  | none => pure ()
  | some m => if m = [0x41, 0x10, 0, 0, 0, 0, 0, 0] then pure () else
      throw "MAG: only magnification 1 is supported"
  let rot ← match e.angle with
    | none => pure 0
    | some a => match quarterTurns a with
      | some k => pure k
      | none => throw "ANGLE: only multiples of 90 degrees are supported"
  pure ⟨mirror, rot, origin⟩

/-- The shapes and references of a finished element. -/
def finishElem (e : ElemFields) : Except String (List LayerRect × List Ref) :=
  match e.kind with
  | 0x08 =>
    match e.layer, e.datatype, e.xy with
    | some l, some d, some ps =>
      match rectOfPolygon ps with
      | some r => .ok ([(layerKey l d, r)], [])
      | none => .error "BOUNDARY: not an axis-parallel rectangle"
    | _, _, _ => .error "BOUNDARY: missing LAYER, DATATYPE or XY"
  | 0x09 =>
    match e.layer, e.datatype, e.xy, e.width with
    | some l, some d, some ps, some w =>
      if w ≤ 0 ∨ w % 2 ≠ 0 then .error "PATH: width must be positive and even" else
      let h := w / 2
      let ends : Option (Int × Int) := match e.pathtype.getD 0 with
        | 0 => if e.bgnextn.isNone ∧ e.endextn.isNone then some (0, 0) else none
        | 2 => if e.bgnextn.isNone ∧ e.endextn.isNone then some (h, h) else none
        | 4 => some (e.bgnextn.getD 0, e.endextn.getD 0)
        | _ => none
      match ends with
      | none => .error "PATH: unsupported path type or extensions"
      | some (e0, e1) =>
        if e0 < 0 ∨ e1 < 0 then .error "PATH: negative extension" else
        match pathRects h e0 e1 true ps with
        | some rs => .ok (rs.map (layerKey l d, ·), [])
        | none => .error "PATH: segments must be axis-parallel, non-empty and not turn back"
    | _, _, _, _ => .error "PATH: missing LAYER, DATATYPE, XY or WIDTH"
  | 0x0A =>
    match e.sname, e.xy with
    | some n, some [o] => do
      let t ← refTrans e o
      pure ([], [⟨n, t⟩])
    | _, _ => .error "SREF: missing SNAME or one XY point"
  | 0x0B =>
    match e.sname, e.xy, e.colrow with
    | some n, some [o, pc, pr], some [cols, rows] => do
      if cols ≤ 0 ∨ rows ≤ 0 then throw "AREF: empty array"
      let dc := pc.1 - o.1; let dc' := pc.2 - o.2
      let dr := pr.1 - o.1; let dr' := pr.2 - o.2
      if dc % cols ≠ 0 ∨ dc' % cols ≠ 0 ∨ dr % rows ≠ 0 ∨ dr' % rows ≠ 0 then
        throw "AREF: the array pitch is not an integer"
      let t ← refTrans e o
      let refs := (List.range rows.toNat).flatMap fun j => (List.range cols.toNat).map fun i =>
        (⟨n, { t with off := (o.1 + i * (dc / cols) + j * (dr / rows),
          o.2 + i * (dc' / cols) + j * (dr' / rows)) }⟩ : Ref)
      pure ([], refs)
    | _, _, _ => .error "AREF: missing SNAME, COLROW or three XY points"
  | 0x0C => .ok ([], [])
  | k => .error s!"element {k} not supported"

/-! ### Decoding a library -/

/-- The state of the decoder between records. -/
inductive DecodeState where
  /-- Before `HEADER`. -/
  | start
  /-- After `HEADER`, before `BGNLIB`. -/
  | header
  /-- After `BGNLIB`, before `LIBNAME`. -/
  | bgnlib
  /-- After `LIBNAME`, before `UNITS`. -/
  | libname
  /-- Between structures (the finished structures in reverse order). -/
  | lib (units : List UInt8) (cells : List Cell)
  /-- After `BGNSTR`, before `STRNAME`. -/
  | bgnstr (units : List UInt8) (cells : List Cell)
  /-- Inside a structure, between elements (shapes and references in reverse order). -/
  | str (units : List UInt8) (cells : List Cell) (cur : Cell)
  /-- Inside an element. -/
  | elem (units : List UInt8) (cells : List Cell) (cur : Cell) (e : ElemFields)
  /-- After `ENDLIB`. -/
  | done (l : Library)

/-- One step of the decoder. -/
def decodeStep : DecodeState → Record → Except String DecodeState
  | .start, r => if r.rtype.toNat == 0x00 then .ok .header else .error "expected HEADER"
  | .header, r => if r.rtype.toNat == 0x01 then .ok .bgnlib else .error "expected BGNLIB"
  | .bgnlib, r => if r.rtype.toNat == 0x02 then .ok .libname else .error "expected LIBNAME"
  | .libname, r =>
    if r.rtype.toNat == 0x03 ∧ r.data.length = 16 then .ok (.lib r.data [])
    else .error "expected UNITS"
  | .lib u cs, r =>
    match r.rtype.toNat with
    | 0x05 => .ok (.bgnstr u cs)
    | 0x04 => .ok (.done ⟨u, cs.reverse⟩)
    | _ => .error "expected BGNSTR or ENDLIB"
  | .bgnstr u cs, r =>
    if r.rtype.toNat == 0x06 then .ok (.str u cs ⟨stripName r.data, [], []⟩)
    else .error "expected STRNAME"
  | .str u cs c, r =>
    match r.rtype.toNat with
    | 0x07 => .ok (.lib u (⟨c.name, c.shapes.reverse, c.refs.reverse⟩ :: cs))
    | k =>
      if [0x08, 0x09, 0x0A, 0x0B, 0x0C].contains k then .ok (.elem u cs c { kind := k })
      else .error s!"record type {k} not supported in a structure"
  | .elem u cs c e, r =>
    if r.rtype.toNat == 0x11 then do
      let (ss, rs) ← finishElem e
      pure (.str u cs ⟨c.name, ss.reverse ++ c.shapes, rs.reverse ++ c.refs⟩)
    else (addField e r).map (.elem u cs c)
  | .done _, _ => .error "records after ENDLIB"

/-- Decode the records of a stream into a library. -/
def decode (rs : List Record) : Except String Library := do
  match ← rs.foldlM decodeStep .start with
  | .done l => pure l
  | _ => throw "stream ends before ENDLIB"

/-! ### Flattening -/

/-- The structure named `name`: the first one with that name. -/
def findCell (cells : List Cell) (name : List UInt8) : Option Cell :=
  cells.find? (·.name == name)

/-- **The denotation**: the shapes of the structure `name` placed by `t`, with the shapes of the
structures it references, recursively to depth `fuel`. -/
def denote (cells : List Cell) : Nat → List UInt8 → Trans → List LayerRect
  | 0, _, _ => []
  | fuel + 1, name, t =>
    match findCell cells name with
    | none => []
    | some c =>
      c.shapes.map t.shape ++ c.refs.flatMap fun r => denote cells fuel r.name (t.comp r.trans)

/-- A flattened structure. -/
structure Flat where
  /-- The structure name. -/
  name : List UInt8
  /-- The height of its reference tree (`1` for a structure without references). -/
  height : Nat
  /-- Its shapes and those of the structures it references, in its coordinates. -/
  shapes : List LayerRect

/-- The flattened shapes of references, from the table of flattened structures, with the
largest height. -/
def refsFlat (tbl : List Flat) : List Ref → Option (Nat × List LayerRect)
  | [] => some (0, [])
  | r :: rs => do
    let e ← tbl.find? (·.name == r.name)
    let (h, fl) ← refsFlat tbl rs
    pure (max e.height h, e.shapes.map r.trans.shape ++ fl)

/-- Flatten the structures in order, each from the flattened structures before it; a repeated
name or a reference to a structure not defined before is rejected. -/
def flattenAll : List Flat → List Cell → Except String (List Flat)
  | tbl, [] => .ok tbl
  | tbl, c :: cs =>
    if tbl.any (·.name == c.name) then .error "repeated structure name" else
    match refsFlat tbl c.refs with
    | none => .error "a reference to a structure not defined before it"
    | some (h, fl) => flattenAll (⟨c.name, h + 1, c.shapes ++ fl⟩ :: tbl) cs

/-- **Flattening**: the shapes of the structure `top` with every reference replaced by the
transformed shapes of the referenced structure. -/
def flatten (cells : List Cell) (top : List UInt8) : Except String (List LayerRect) := do
  let tbl ← flattenAll [] cells
  match tbl.find? (·.name == top) with
  | some e => pure e.shapes
  | none => throw "no structure with the top name"

/-! ### Flattening computes the denotation -/

/-- The denotation under a transformation is the transformed denotation. -/
theorem denote_trans (cells : List Cell) :
    ∀ (fuel : Nat) (name : List UInt8) (t : Trans),
      denote cells fuel name t = (denote cells fuel name .id).map t.shape
  | 0, _, _ => rfl
  | fuel + 1, name, t => by
    simp only [denote]
    split
    · rfl
    · simp only [List.map_append, List.map_map, List.map_flatMap]
      congr 1
      · exact List.map_congr_left fun s _ => by simp [Trans.shape_id]
      · refine List.flatMap_congr fun r _ => ?_
        rw [denote_trans cells fuel r.name, denote_trans cells fuel r.name (Trans.id.comp _),
          List.map_map]
        exact List.map_congr_left fun s _ => by simp [Trans.shape_comp, Trans.shape_id]

private theorem find_eq_of_not_mem {pre rest : List Cell} {c : Cell}
    (h : ∀ d ∈ pre, d.name ≠ c.name) :
    findCell (pre ++ c :: rest) c.name = some c := by
  simp only [findCell, List.find?_append]
  rw [List.find?_eq_none.2 (fun d hd => by simpa using h d hd)]
  simp

/-- The invariant of `flattenAll`: every entry is the denotation of its name for every fuel at
least its height, and heights are bounded by the table size. -/
private def Inv (cells : List Cell) (tbl : List Flat) : Prop :=
  ∀ e ∈ tbl, e.height ≤ tbl.length ∧
    ∀ fuel, e.height ≤ fuel → denote cells fuel e.name .id = e.shapes

private theorem refsFlat_spec {cells : List Cell} {tbl : List Flat} (hI : Inv cells tbl) :
    ∀ (refs : List Ref) (h : Nat) (fl : List LayerRect), refsFlat tbl refs = some (h, fl) →
      h ≤ tbl.length ∧ ∀ fuel, h ≤ fuel →
        refs.flatMap (fun r => denote cells fuel r.name (Trans.id.comp r.trans)) = fl
  | [], h, fl, hr => by
    simp only [refsFlat, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp
  | r :: rs, h, fl, hr => by
    simp only [refsFlat, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨e, he, ⟨h', fl'⟩, hrs, hhf⟩ := hr
    simp only [Prod.mk.injEq] at hhf
    obtain ⟨rfl, rfl⟩ := hhf
    have hmem := List.mem_of_find?_eq_some he
    have hname : e.name = r.name := by simpa using List.find?_some he
    obtain ⟨hle, hden⟩ := hI e hmem
    obtain ⟨hle', hden'⟩ := refsFlat_spec hI rs h' fl' hrs
    refine ⟨max_le hle hle', fun fuel hf => ?_⟩
    simp only [List.flatMap_cons]
    rw [hden' fuel (le_trans (le_max_right _ _) hf), denote_trans, ← hname,
      hden fuel (le_trans (le_max_left _ _) hf)]
    congr 1
    exact List.map_congr_left fun s _ => Trans.shape_id_comp _ s

private theorem flattenAll_spec (cells : List Cell) :
    ∀ (pre rest : List Cell) (tbl out : List Flat), pre ++ rest = cells →
      tbl.map (·.name) = (pre.map (·.name)).reverse → Inv cells tbl →
      flattenAll tbl rest = .ok out → Inv cells out ∧ out.length = cells.length
  | pre, [], tbl, out, hc, hn, hI, h => by
    simp only [flattenAll, Except.ok.injEq] at h
    subst h
    refine ⟨hI, ?_⟩
    have := congrArg List.length hn
    simp only [List.length_map, List.length_reverse] at this
    rw [← hc, List.append_nil, this]
  | pre, c :: rest, tbl, out, hc, hn, hI, h => by
    simp only [flattenAll] at h
    split_ifs at h with hdup
    split at h
    · cases h
    · rename_i h' fl hr
      have hnot : ∀ d ∈ pre, d.name ≠ c.name := by
        intro d hd heq
        apply hdup
        have : c.name ∈ tbl.map (·.name) := by rw [hn]; simpa using ⟨d, hd, heq⟩
        obtain ⟨e, he, hec⟩ := List.mem_map.1 this
        exact List.any_eq_true.2 ⟨e, he, by simp [hec]⟩
      obtain ⟨hle, hden⟩ := refsFlat_spec hI c.refs h' fl hr
      refine flattenAll_spec cells (pre ++ [c]) rest _ out (by simpa using hc) (by simp [hn])
        ?_ h
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨by simp; omega, fun fuel hf => ?_⟩
        simp only at hf
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        have hfind : findCell cells c.name = some c := hc ▸ find_eq_of_not_mem hnot
        simp only [denote, hfind]
        rw [hden f (by omega)]
        congr 1
        exact (List.map_congr_left fun s _ => Trans.shape_id s).trans (List.map_id _)
      · obtain ⟨h1, h2⟩ := hI e he
        exact ⟨by simp; omega, h2⟩

/-- **Flattening computes the denotation**: if flattening accepts the structure `top`, then
for every fuel at least the number of structures, the denotation of `top` placed by `t` is
the flattened list transformed by `t`. In particular the denotation does not depend on the
fuel, so no reference path is cut short. -/
theorem denote_of_flatten {cells : List Cell} {top : List UInt8} {shapes : List LayerRect}
    (h : flatten cells top = .ok shapes) {fuel : Nat} (hf : cells.length ≤ fuel) (t : Trans) :
    denote cells fuel top t = shapes.map t.shape := by
  simp only [flatten, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i tbl htbl
    split at h
    · rename_i e he
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hI, hlen⟩ := flattenAll_spec cells [] cells [] tbl rfl rfl (by simp [Inv]) htbl
      have hname : e.name = top := by simpa using List.find?_some he
      obtain ⟨hle, hden⟩ := hI e (List.mem_of_find?_eq_some he)
      rw [denote_trans, ← hname, hden fuel (by omega)]
    · cases h

/-! ### Examples -/

/-- A small library: a structure `A` with one rectangle, and a structure `T` with a mirrored,
quarter-turned reference to `A` and a two-segment path. -/
private def exCells : List Cell :=
  [⟨[0x41], [(layerKey 1 0, ⟨0, 0, 4, 2⟩)], []⟩,
    ⟨[0x54], [], [⟨[0x41], ⟨true, 1, (10, 0)⟩⟩]⟩]

/-- Mirroring `[0, 4] × [0, 2]` gives `[0, 4] × [-2, 0]`; a quarter turn gives `[0, 2] × [0, 4]`;
the offset gives `[10, 12] × [0, 4]`. -/
private example :
    (flatten exCells [0x54]).toOption = some [(layerKey 1 0, ⟨10, 0, 12, 4⟩)] := by
  decide +kernel

/-- A reference to a structure defined later (or to itself) is rejected. -/
private example : (flatten [⟨[0x54], [], [⟨[0x54], .id⟩]⟩] [0x54]).toOption = none := by
  decide +kernel

/-- A path of width 2 with a right-angle turn, flush ends (path type 0): one rectangle per
segment, both extended by the half-width into the corner square. -/
private example :
    pathRects 1 0 0 true [(0, 0), (10, 0), (10, 10)] = some [⟨0, -1, 11, 1⟩, ⟨9, -1, 11, 10⟩] := by
  decide +kernel

/-- A rectangle given clockwise, and a polygon with a diagonal edge (rejected). -/
private example : rectOfPolygon [(0, 0), (0, 5), (3, 5), (3, 0), (0, 0)] = some ⟨0, 0, 3, 5⟩ ∧
    rectOfPolygon [(0, 0), (3, 1), (3, 5), (0, 5), (0, 0)] = none := by
  decide +kernel

/-- The bytes of a stream with two structures: `A` holds a rectangle `[0, 4] × [0, 2]` on layer
1 and a label; `T` holds an array reference to `A` (two columns 10 apart, turned a quarter turn)
and a path of width 2 with half-width extensions (path type 2). -/
private def exBytes : List UInt8 :=
  [0, 6, 0, 2, 2, 88, 0, 28, 1, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 2, 6, 76, 73, 66, 0, 0, 20, 3, 5, 62, 65,
    137, 55, 75, 198, 167, 240, 57, 68, 184, 47, 160, 155, 90, 84, 0, 28,
    5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 65, 0,
    0, 4, 8, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2, 0, 0,
    0, 44, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
    0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0,
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 17, 0,
    0, 4, 12, 0, 0, 6, 13, 2, 0, 1, 0, 6, 22, 2, 0, 0,
    0, 12, 16, 3, 0, 0, 0, 1, 0, 0, 0, 1, 0, 6, 25, 6,
    97, 0, 0, 4, 17, 0, 0, 4, 7, 0, 0, 28, 5, 2, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 84, 0, 0, 4, 11, 0,
    0, 6, 18, 6, 65, 0, 0, 6, 26, 1, 0, 0, 0, 12, 28, 5,
    66, 90, 0, 0, 0, 0, 0, 0, 0, 8, 19, 2, 0, 2, 0, 1,
    0, 28, 16, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 4, 17, 0,
    0, 4, 9, 0, 0, 6, 13, 2, 0, 1, 0, 6, 14, 2, 0, 0,
    0, 6, 33, 2, 0, 2, 0, 8, 15, 3, 0, 0, 0, 2, 0, 20,
    16, 3, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0,
    0, 20, 0, 4, 17, 0, 0, 4, 7, 0, 0, 4, 4, 0]

/-- Read, decoded and flattened: the path, then the two turned copies of the rectangle. -/
private example :
    ((read exBytes).bind fun rs => (decode rs).toOption.bind fun l =>
        (flatten l.cells [0x54]).toOption) =
      some [(layerKey 1 0, ⟨-1, 9, 1, 21⟩), (layerKey 1 0, ⟨-2, 0, 0, 4⟩),
        (layerKey 1 0, ⟨8, 0, 10, 4⟩)] := by
  decide +kernel

end Gds

end Cslib.Layout
