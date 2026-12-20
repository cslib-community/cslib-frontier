/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Layout.GdsRecord
public import CslibFrontier.Languages.Layout.ShapeNets
import Mathlib.Dynamics.PeriodicPts.Defs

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
* **Decoding** (`Cslib.Layout.Gds.decode`): a check of a subset of the record grammar (Calma
  GDSII stream 6.0) that keeps what flattening needs. Every record must have the data type and
  data length of its record type (markers carry no data), records come in the order of the
  grammar, and the fields of an element come in the grammar's order, each at most once, with the
  required ones present. A `BOUNDARY` must be a rectangle (`Cslib.Layout.Gds.rectOfPolygon_spec`:
  its vertices are the rectangle's corners). A `PATH` must have horizontal or vertical segments
  that do not turn back, an even positive width, path type 0, 2 or 4, and end segments long
  enough for their end type; its rectangles are exactly its outline, the points within the
  half-width of its adjusted centre line (`Cslib.Layout.Gds.mem_pathRects`). An `SREF` or `AREF`
  must have magnification `1`, an angle that is a multiple of 90 degrees and no absolute flags,
  and an `AREF` becomes one reference per array element. `TEXT` elements are checked and
  skipped. Every other record type, element or field is rejected with an error message. Decoded
  shapes have positive width and height (`Cslib.Layout.Gds.proper_of_decode`).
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
* `Cslib.Layout.Gds.rectOfPolygon_spec`, `Cslib.Layout.Gds.mem_pathRects`: the rectangles of a
  boundary and of a path cover exactly the element's area.
* `Cslib.Layout.Gds.proper_of_decode`: decoded shapes are not inverted or degenerate.
* `Cslib.Layout.Gds.layerKey_inj`: layer numbers tell layer and data type pairs apart.
* `Cslib.Layout.Gds.denote_of_flatten`: flattening computes the denotation.
## Implementation notes

The section is `@[expose]`: clients evaluate `decode` and `flatten` on concrete streams with
`decide +kernel` in other modules, which needs every definition they call to unfold there.

The outline of a path is a model: the points within the half-width of the centre line with
adjusted ends (`Cslib.Layout.Gds.adjustEnds`), as for horizontal and vertical segments with
right-angle or straight joins. Paths outside the supported subset are rejected rather than
approximated.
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
    R^[n] x = R^[n % 4] x :=
  (Function.IsPeriodicPt.iterate_mod_apply (hR x) n).symm

private theorem mirror_iterate (hMR : ∀ x, M (R x) = R^[3] (M x)) (k : Nat) (x : α) :
    M (R^[k] x) = R^[3 * k] (M x) := by
  rw [Function.iterate_mul]
  exact (Function.Semiconj.iterate_right (f := M) (ga := R) (gb := R^[3]) hMR k) x

/-- Composition in the dihedral group of the square. -/
private theorem d4_d4 (hR : ∀ x, R^[4] x = x) (hM : ∀ x, M (M x) = x)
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
private theorem d4_shift {β : Type} {R' M' : β → β} {sh : β → α → α}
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
private theorem d4_rel {β : Type} {R' M' : β → β} {P : α → β → Prop}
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

/-- A rectangle turned a quarter turn counterclockwise about the origin. -/
def rot90 (r : Rect) : Rect := ⟨-r.y1, r.x0, -r.y0, r.x1⟩

/-- A rectangle mirrored in the x-axis. -/
def flip (r : Rect) : Rect := ⟨r.x0, -r.y1, r.x1, -r.y0⟩

/-- A rectangle translated by `d`. -/
def shift (d : Int × Int) (r : Rect) : Rect := ⟨r.x0 + d.1, r.y0 + d.2, r.x1 + d.1, r.y1 + d.2⟩

/-- A rectangle grown by `h` on every side. -/
def expand (h : Int) (r : Rect) : Rect := ⟨r.x0 - h, r.y0 - h, r.x1 + h, r.y1 + h⟩

end Rect

/-- The point `p` is within `h` of the point `c` in each coordinate. -/
def Near (h : Int) (p c : Int × Int) : Prop :=
  c.1 - h ≤ p.1 ∧ p.1 ≤ c.1 + h ∧ c.2 - h ≤ p.2 ∧ p.2 ≤ c.2 + h

/-- **Growing a rectangle** by `h ≥ 0` gives the points within `h` of one of its points, for a
rectangle that is not inverted. -/
theorem Rect.mem_expand_iff {r : Rect} (hr : r.x0 ≤ r.x1 ∧ r.y0 ≤ r.y1) {h : Int} (hh : 0 ≤ h)
    (p : Int × Int) : (r.expand h).Mem p ↔ ∃ c, r.Mem c ∧ Near h p c := by
  constructor
  · intro hp
    refine ⟨(max r.x0 (min p.1 r.x1), max r.y0 (min p.2 r.y1)), ?_⟩
    simp only [Rect.Mem, Rect.expand, Near] at hp ⊢
    simp only [Int.min_def, Int.max_def]
    split_ifs <;> omega
  · rintro ⟨c, hc, hn⟩
    simp only [Rect.Mem, Rect.expand, Near] at hc hn ⊢
    omega

/-- The box spanned by two points: for a horizontal or vertical segment, its points
(`Cslib.Layout.mem_segBox_iff`). -/
def segBox (a b : Int × Int) : Rect := ⟨min a.1 b.1, min a.2 b.2, max a.1 b.1, max a.2 b.2⟩

/-- A segment box is not inverted. -/
theorem segBox_wf (a b : Int × Int) : (segBox a b).x0 ≤ (segBox a b).x1 ∧
    (segBox a b).y0 ≤ (segBox a b).y1 := by
  simp only [segBox, Int.min_def, Int.max_def]
  split_ifs <;> omega

/-- `c` lies on the horizontal or vertical segment from `a` to `b`. -/
def OnSeg (a b c : Int × Int) : Prop :=
  (a.2 = b.2 ∧ c.2 = a.2 ∧ min a.1 b.1 ≤ c.1 ∧ c.1 ≤ max a.1 b.1) ∨
    (a.1 = b.1 ∧ c.1 = a.1 ∧ min a.2 b.2 ≤ c.2 ∧ c.2 ≤ max a.2 b.2)

/-- The box of a horizontal or vertical segment is the segment. -/
theorem mem_segBox_iff {a b : Int × Int} (h : a.1 = b.1 ∨ a.2 = b.2) (c : Int × Int) :
    (segBox a b).Mem c ↔ OnSeg a b c := by
  simp only [Rect.Mem, segBox, OnSeg, Int.min_def, Int.max_def]
  split_ifs <;> omega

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
def shape (t : Trans) (s : LayerRect) : LayerRect := ⟨s.layer, t.rect s.box⟩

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

/-- The layer number of the layer `layer` and data type `datatype`: `layer * 65536 + datatype`.
Pairs with data types below `65536` get distinct numbers (`Cslib.Layout.Gds.layerKey_inj`);
the decoder reads both from non-negative 2-byte integers, which are below `2 ^ 15`
(`Cslib.Layout.Gds.natInt16_lt`). -/
def layerKey (layer datatype : Nat) : Nat := layer * 65536 + datatype

/-- Distinct layer and data type pairs have distinct layer numbers, for data types below
`65536`. -/
theorem layerKey_inj {l l' d d' : Nat} (hd : d < 65536) (hd' : d' < 65536) :
    layerKey l d = layerKey l' d' ↔ l = l' ∧ d = d' := by
  unfold layerKey
  constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; rfl

/-! ### Records of the supported grammar -/

/-- The data type and the data length (`none`: any length, read by the field's reader) of each
supported record type; `none` for an unsupported record type. -/
def recordShape : Nat → Option (Nat × Option Nat)
  | 0x00 => some (2, some 2)
  | 0x01 => some (2, some 24)
  | 0x02 => some (6, none)
  | 0x03 => some (5, some 16)
  | 0x04 => some (0, some 0)
  | 0x05 => some (2, some 24)
  | 0x06 => some (6, none)
  | 0x07 => some (0, some 0)
  | 0x08 | 0x09 | 0x0A | 0x0B | 0x0C | 0x11 => some (0, some 0)
  | 0x0D | 0x0E | 0x16 | 0x21 => some (2, some 2)
  | 0x0F | 0x30 | 0x31 => some (3, some 4)
  | 0x10 => some (3, none)
  | 0x12 | 0x19 => some (6, none)
  | 0x13 => some (2, some 4)
  | 0x17 | 0x1A => some (1, some 2)
  | 0x1B | 0x1C => some (5, some 8)
  | _ => none

/-- A record has the data type and data length of its record type: `HEADER` (2-byte integer),
`BGNLIB` and `BGNSTR` (twelve 2-byte integers), `UNITS` (two 8-byte reals), the markers
`ENDLIB`, `ENDSTR`, `BOUNDARY`, `PATH`, `SREF`, `AREF`, `TEXT`, `ENDEL` (no data), and so on. -/
def recordOk (r : Record) : Bool :=
  match recordShape r.rtype.toNat with
  | some (dt, len) => r.dtype.toNat == dt && len.all (· == r.data.length)
  | none => false

/-! ### Decoding elements -/

/-- The fields of an element read so far. -/
structure ElemFields where
  /-- The record type that opened the element (`BOUNDARY`, `PATH`, `SREF`, `AREF`, `TEXT`). -/
  kind : Nat
  /-- The least position (`Cslib.Layout.Gds.fieldRank`) the next field may have. -/
  next : Nat := 0
  /-- The record types of the fields read. -/
  seen : List Nat := []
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
def natInt16 (what : String) (data : List UInt8) : Except String Nat :=
  match oneInt16 what data with
  | .ok z => if 0 ≤ z then .ok z.toNat else .error s!"{what}: negative"
  | .error e => .error e

private theorem int16Of_lt (a b : UInt8) : int16Of a b < 2 ^ 15 := by
  have := a.toNat_lt; have := b.toNat_lt
  unfold int16Of; dsimp only; split <;> omega

private theorem int16s_lt : ∀ {bs : List UInt8} {zs : List Int}, int16s bs = some zs →
    ∀ z ∈ zs, z < 2 ^ 15
  | [], zs, h => by simp only [int16s, Option.some.injEq] at h; subst h; simp
  | a :: b :: rest, zs, h => by
    simp only [int16s] at h
    obtain ⟨zs', h', rfl⟩ := Option.map_eq_some_iff.mp h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact int16Of_lt a b
    · exact int16s_lt h' z hz
  | [_], _, h => by simp [int16s] at h

/-- A non-negative 2-byte integer is below `2 ^ 15`. -/
theorem natInt16_lt {what : String} {data : List UInt8} {n : Nat}
    (h : natInt16 what data = .ok n) : n < 2 ^ 15 := by
  unfold natInt16 at h
  split at h
  · rename_i z hz
    split_ifs at h with h0
    · simp only [Except.ok.injEq] at h
      subst h
      unfold oneInt16 at hz
      split at hz
      · rename_i z' hzs
        simp only [Except.ok.injEq] at hz
        subst hz
        have := int16s_lt hzs z' (by simp)
        omega
      · cases hz
  · cases h

/-- The position of a field in its element's record order (Calma GDSII stream 6.0, restricted
to the supported fields), for each supported element kind; fields must come in increasing
position, so each at most once. -/
def fieldRank (kind rt : Nat) : Option Nat :=
  match kind with
  | 0x08 => [0x0D, 0x0E, 0x10].idxOf? rt
  | 0x09 => [0x0D, 0x0E, 0x21, 0x0F, 0x30, 0x31, 0x10].idxOf? rt
  | 0x0A => [0x12, 0x1A, 0x1B, 0x1C, 0x10].idxOf? rt
  | 0x0B => [0x12, 0x1A, 0x1B, 0x1C, 0x13, 0x10].idxOf? rt
  | 0x0C => [0x0D, 0x16, 0x17, 0x21, 0x0F, 0x1A, 0x1B, 0x1C, 0x10, 0x19].idxOf? rt
  | _ => none

/-- The fields each element kind must have. -/
def required : Nat → List Nat
  | 0x08 => [0x0D, 0x0E, 0x10]
  | 0x09 => [0x0D, 0x0E, 0x0F, 0x10]
  | 0x0A => [0x12, 0x10]
  | 0x0B => [0x12, 0x13, 0x10]
  | 0x0C => [0x0D, 0x16, 0x10, 0x19]
  | _ => []

/-- Read one field record of an element: it must be a field of the element's kind, after the
fields already read. `TEXT` fields are checked for order and shape but not kept. -/
def addField (e : ElemFields) (r : Record) : Except String ElemFields := do
  let rt := r.rtype.toNat
  let some k := fieldRank e.kind rt | throw s!"record type {rt} not allowed in element {e.kind}"
  if k < e.next then throw s!"record type {rt} out of order or repeated in element {e.kind}"
  let e := { e with next := k + 1, seen := rt :: e.seen }
  if e.kind == 0x0C then return e
  match rt with
  | 0x0D => return { e with layer := some (← natInt16 "LAYER" r.data) }
  | 0x0E => return { e with datatype := some (← natInt16 "DATATYPE" r.data) }
  | 0x0F => return { e with width := some (← oneInt32 "WIDTH" r.data) }
  | 0x21 => return { e with pathtype := some (← oneInt16 "PATHTYPE" r.data) }
  | 0x30 => return { e with bgnextn := some (← oneInt32 "BGNEXTN" r.data) }
  | 0x31 => return { e with endextn := some (← oneInt32 "ENDEXTN" r.data) }
  | 0x12 => return { e with sname := some (stripName r.data) }
  | 0x1A => return { e with strans := some r.data }
  | 0x1B => return { e with mag := some r.data }
  | 0x1C => return { e with angle := some r.data }
  | 0x13 =>
    match int16s r.data with
    | some cr => return { e with colrow := some cr }
    | none => throw "COLROW: expected 2-byte integers"
  | 0x10 =>
    match points r.data with
    | some ps => return { e with xy := some ps }
    | none => throw "XY: expected pairs of 4-byte integers"
  | _ => throw s!"record type {rt} not allowed in an element"

/-! ### Boundaries -/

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

/-- **A boundary rectangle is its polygon**: the rectangle has positive width and height, every
vertex of the polygon is one of its corners, and every corner is a vertex. -/
theorem rectOfPolygon_spec {ps : List (Int × Int)} {r : Rect} (h : rectOfPolygon ps = some r) :
    r.x0 < r.x1 ∧ r.y0 < r.y1 ∧
      (∀ p ∈ ps, (p.1 = r.x0 ∨ p.1 = r.x1) ∧ (p.2 = r.y0 ∨ p.2 = r.y1)) ∧
      ∀ x ∈ [r.x0, r.x1], ∀ y ∈ [r.y0, r.y1], (x, y) ∈ ps := by
  match ps, h with
  | [⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩], h =>
    simp only [rectOfPolygon] at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Prod.mk.injEq, ne_eq] at hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      Prod.mk.injEq, Int.min_def, Int.max_def]
    split_ifs <;> omega

/-! ### Paths -/

/-- The unit step from `a` toward `b`, on a horizontal or vertical segment. -/
def unitStep (a b : Int × Int) : Int × Int := (Int.sign (b.1 - a.1), Int.sign (b.2 - a.2))

/-- The point `a` moved by `s` steps `d`. -/
def moveBy (s : Int) (a d : Int × Int) : Int × Int := (a.1 + s * d.1, a.2 + s * d.2)

/-- A segment of a polyline, from `start` to `stop`. -/
structure Seg where
  /-- The first point. -/
  start : Int × Int
  /-- The last point. -/
  stop : Int × Int
  deriving DecidableEq, Repr

/-- The segments of a polyline, as pairs of consecutive points. -/
def segs (ps : List (Int × Int)) : List Seg := List.zipWith Seg.mk ps ps.tail

/-- **The centre line of a path's outline.** For a path of half-width `h` with end extensions
`e0` (start) and `e1` (end), the first point is moved by `h - e0` toward the second and the last
point by `h - e1` toward the one before it. With horizontal and vertical segments, the outline
of the path is the set of points within `h` (in each coordinate) of this centre line: a flush
end (`e = 0`) stops at its end point, an end extended by the half-width (`e = h`, path type 2)
keeps its point, and a right-angle turn gets its corner square. -/
def adjustEnds (h e0 e1 : Int) : List (Int × Int) → List (Int × Int)
  | a :: b :: rest =>
    let ps := moveBy (h - e0) a (unitStep a b) :: b :: rest
    match ps.reverse with
    | z :: y :: rest' => (moveBy (h - e1) z (unitStep z y) :: y :: rest').reverse
    | _ => ps
  | ps => ps

/-- A segment is horizontal or vertical and not a point. -/
def axisSeg (s : Seg) : Bool := (s.start.1 == s.stop.1) != (s.start.2 == s.stop.2)

/-- Two consecutive segments `a → b → c` turn back on themselves. -/
def reverses (a b c : Int × Int) : Bool :=
  decide ((b.1 - a.1) * (c.1 - b.1) < 0 ∨ (b.2 - a.2) * (c.2 - b.2) < 0)

/-- A segment of the adjusted centre line keeps the direction of its segment (it may shrink to
a point, but not turn around). -/
def keepsDir (s t : Seg) : Bool :=
  decide (0 ≤ (t.stop.1 - t.start.1) * (s.stop.1 - s.start.1) +
      (t.stop.2 - t.start.2) * (s.stop.2 - s.start.2)) &&
    (t.start.1 == t.stop.1 || t.start.2 == t.stop.2)

/-- Two consecutive segments of the polyline turn back on themselves. -/
def turnsBack : List (Int × Int) → Bool
  | a :: b :: c :: rest => reverses a b c || turnsBack (b :: c :: rest)
  | _ => false

/-- The rectangles of a path of half-width `h` with at least two segments through `ps` with end
extensions `e0` and `e1`: the boxes of the segments of the adjusted centre line
(`Cslib.Layout.Gds.adjustEnds`), grown by `h`. Rejected unless every segment is horizontal or
vertical and not a point, no two consecutive segments turn back, and the adjusted centre line
keeps the direction of every segment (so each end segment is long enough for its end type). -/
def pathRects (h e0 e1 : Int) (ps : List (Int × Int)) : Option (List Rect) :=
  let q := adjustEnds h e0 e1 ps
  if 3 ≤ ps.length && (segs ps).all axisSeg &&
      !turnsBack ps &&
      (List.zipWith keepsDir (segs ps) (segs q)).all id &&
      (segs q).all (fun t => t.start.1 == t.stop.1 || t.start.2 == t.stop.2) then
    some ((segs q).map fun t => (segBox t.start t.stop).expand h)
  else none

/-- **The rectangles of a path are its outline**: a point lies in one of them exactly when it is
within `h` (in each coordinate) of a point of a segment of the adjusted centre line. -/
theorem mem_pathRects {h e0 e1 : Int} {ps : List (Int × Int)} {rs : List Rect}
    (hp : pathRects h e0 e1 ps = some rs) (hh : 0 ≤ h) (p : Int × Int) :
    (∃ r ∈ rs, r.Mem p) ↔
      ∃ t ∈ segs (adjustEnds h e0 e1 ps), ∃ c, OnSeg t.start t.stop c ∧ Near h p c := by
  unfold pathRects at hp
  dsimp only at hp
  split_ifs at hp with hc
  simp only [Option.some.injEq] at hp
  subst hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have hax := hc.2
  simp only [List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  rw [Rect.mem_expand_iff (segBox_wf t.start t.stop) hh]
  refine exists_congr fun c => and_congr_left fun _ => ?_
  exact mem_segBox_iff (by simpa using hax t ht) c

/-- A shape with positive width and height. -/
def Proper (s : LayerRect) : Prop := s.box.x0 < s.box.x1 ∧ s.box.y0 < s.box.y1

private theorem proper_expand {h : Int} (hh : 1 ≤ h) (a b : Int × Int) (l : Nat) :
    Proper ⟨l, (segBox a b).expand h⟩ := by
  simp only [Proper, Rect.expand, segBox, Int.min_def, Int.max_def]
  split_ifs <;> omega

/-- The ends of the straight path from `a` to `b` extended by `e0` beyond `a` and `e1` beyond
`b`. -/
def extendSeg (e0 e1 : Int) (a b : Int × Int) : (Int × Int) × (Int × Int) :=
  (moveBy (-e0) a (unitStep a b), moveBy (-e1) b (unitStep b a))

/-- A rectangle grown by `h` across a horizontal (`horiz`) or vertical direction only. -/
def growAcross (h : Int) (horiz : Bool) (r : Rect) : Rect :=
  if horiz then ⟨r.x0, r.y0 - h, r.x1, r.y1 + h⟩ else ⟨r.x0 - h, r.y0, r.x1 + h, r.y1⟩

/-- `p` is across from `c`, within `h`, for a horizontal (`horiz`) or vertical segment: above
or below `c` for a horizontal one, beside it for a vertical one. -/
def Across (h : Int) (horiz : Bool) (p c : Int × Int) : Prop :=
  if horiz then p.1 = c.1 ∧ c.2 - h ≤ p.2 ∧ p.2 ≤ c.2 + h
  else p.2 = c.2 ∧ c.1 - h ≤ p.1 ∧ p.1 ≤ c.1 + h

/-- Growing across gives the points across from a point of the rectangle. -/
theorem Rect.mem_growAcross_iff {r : Rect} (hr : r.x0 ≤ r.x1 ∧ r.y0 ≤ r.y1) {h : Int}
    (hh : 0 ≤ h) (horiz : Bool) (p : Int × Int) :
    (growAcross h horiz r).Mem p ↔ ∃ c, r.Mem c ∧ Across h horiz p c := by
  cases horiz
  · simp only [growAcross, Across, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hp
      refine ⟨(max r.x0 (min p.1 r.x1), p.2), ?_⟩
      simp only [Rect.Mem, true_and] at hp ⊢
      simp only [Int.min_def, Int.max_def]
      split_ifs <;> omega
    · rintro ⟨c, hc, hn⟩
      simp only [Rect.Mem] at hc hn ⊢
      omega
  · simp only [growAcross, Across, ↓reduceIte]
    constructor
    · intro hp
      refine ⟨(p.1, max r.y0 (min p.2 r.y1)), ?_⟩
      simp only [Rect.Mem, true_and] at hp ⊢
      simp only [Int.min_def, Int.max_def]
      split_ifs <;> omega
    · rintro ⟨c, hc, hn⟩
      simp only [Rect.Mem] at hc hn ⊢
      omega

/-- The rectangle of a straight path of half-width `h` from `a` to `b`, given its extended
segment from `u` to `v`. -/
def straightRectOf (h : Int) (a b u v : Int × Int) : Option Rect :=
  if axisSeg ⟨a, b⟩ && keepsDir ⟨a, b⟩ ⟨u, v⟩ && u != v &&
      ((a.2 == b.2) && u.2 == v.2 || !(a.2 == b.2) && u.1 == v.1) then
    some (growAcross h (a.2 == b.2) (segBox u v))
  else none

/-- The rectangle of a straight path (one segment) of half-width `h` from `a` to `b` with end
extensions `e0` and `e1`: the extended segment grown by `h` across it. Rejected unless the
segment is horizontal or vertical and not a point, and the extended segment keeps its direction
and is not a point. -/
def straightRect (h e0 e1 : Int) (a b : Int × Int) : Option Rect :=
  straightRectOf h a b (extendSeg e0 e1 a b).1 (extendSeg e0 e1 a b).2

/-- **The rectangle of a straight path is its outline**: the points across the extended
segment from one of its points, within `h`. -/
theorem mem_straightRect {h e0 e1 : Int} {a b : Int × Int} {r : Rect}
    (hp : straightRect h e0 e1 a b = some r) (hh : 0 ≤ h) (p : Int × Int) :
    r.Mem p ↔ ∃ c, OnSeg (extendSeg e0 e1 a b).1 (extendSeg e0 e1 a b).2 c ∧
      Across h (a.2 == b.2) p c := by
  unfold straightRect straightRectOf at hp
  split_ifs at hp with hc
  simp only [Option.some.injEq] at hp
  subst hp
  rw [Rect.mem_growAcross_iff (segBox_wf _ _) hh]
  refine exists_congr fun c => and_congr_left fun _ => mem_segBox_iff ?_ c
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc.2 with ⟨-, h2⟩ | ⟨-, h1⟩
  · exact .inr h2
  · exact .inl h1

/-- The rectangles of a path: one for a straight path, one per segment otherwise. -/
def pathRectsAll (h e0 e1 : Int) (ps : List (Int × Int)) : Option (List Rect) :=
  match ps with
  | [a, b] => (straightRect h e0 e1 a b).map ([·])
  | _ => pathRects h e0 e1 ps

private theorem proper_box {r : Rect} (h : r.x0 < r.x1 ∧ r.y0 < r.y1) (l : Nat) :
    Proper ⟨l, r⟩ := h

private theorem pathRectsAll_proper {h e0 e1 : Int} (hh : 1 ≤ h) {ps : List (Int × Int)}
    {rs : List Rect} (hp : pathRectsAll h e0 e1 ps = some rs) (l : Nat) :
    ∀ r ∈ rs, Proper ⟨l, r⟩ := by
  unfold pathRectsAll at hp
  split at hp
  · rename_i a b
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hp
    simp only [List.mem_singleton, forall_eq]
    unfold straightRect at hr
    generalize (extendSeg e0 e1 a b).1 = u at hr
    generalize (extendSeg e0 e1 a b).2 = v at hr
    unfold straightRectOf at hr
    split_ifs at hr with hc
    simp only [Option.some.injEq] at hr
    subst hr
    obtain ⟨a1, a2⟩ := u
    obtain ⟨b1, b2⟩ := v
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Prod.mk.injEq, Bool.or_eq_true,
      beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    obtain ⟨⟨-, hne⟩, hd⟩ := hc
    apply proper_box
    by_cases hab : a.2 = b.2
    · have h2 : a2 = b2 := by rcases hd with ⟨-, h⟩ | ⟨h, -⟩ <;> [exact h; exact absurd hab h]
      simp only [growAcross, segBox, hab, beq_self_eq_true, ↓reduceIte, Int.min_def,
        Int.max_def]
      split_ifs <;> omega
    · have h1 : a1 = b1 := by rcases hd with ⟨h, -⟩ | ⟨-, h⟩ <;> [exact absurd h hab; exact h]
      simp only [growAcross, segBox, beq_eq_false_iff_ne.2 hab, Bool.false_eq_true, ↓reduceIte,
        Int.min_def, Int.max_def]
      split_ifs <;> omega
  · unfold pathRects at hp
    dsimp only at hp
    split_ifs at hp
    simp only [Option.some.injEq] at hp
    subst hp
    simp only [List.mem_map]
    rintro r ⟨t, -, rfl⟩
    exact proper_expand hh t.start t.stop l

/-- An adjusted centre line has as many points as the path. -/
theorem length_adjustEnds (h e0 e1 : Int) (ps : List (Int × Int)) :
    (adjustEnds h e0 e1 ps).length = ps.length := by
  unfold adjustEnds
  split
  · rename_i a b rest
    dsimp only
    split
    · rename_i z y rest' hr
      have := congrArg List.length hr
      simp only [List.length_reverse, List.length_cons] at this ⊢
      omega
    · rfl
  · rfl

/-! ### References -/

/-- The 8-byte reals accepted as an angle: `0`, `90`, `180`, `270` degrees, as quarter turns. -/
def quarterTurns (bs : List UInt8) : Option Nat :=
  if bs = [0, 0, 0, 0, 0, 0, 0, 0] then some 0
  else if bs = [0x42, 0x5A, 0, 0, 0, 0, 0, 0] then some 1
  else if bs = [0x42, 0xB4, 0, 0, 0, 0, 0, 0] then some 2
  else if bs = [0x43, 0x10, 0xE0, 0, 0, 0, 0, 0] then some 3
  else none

/-- The transformation of a reference at `origin`, from its `STRANS`, `MAG` and `ANGLE`
fields: only the mirror flag may be set, `MAG` and `ANGLE` need `STRANS`, the magnification
must be `1` and the angle a multiple of 90 degrees. -/
def refTrans (e : ElemFields) (origin : Int × Int) : Except String Trans := do
  if e.strans.isNone && (e.mag.isSome || e.angle.isSome) then
    throw "MAG or ANGLE without STRANS"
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

/-! ### Finishing an element -/

/-- The end extensions of a path of half-width `h`: path type 0 (flush), 2 (extended by the
half-width) or 4 (given extensions, by default 0). -/
def pathEnds (h : Int) (e : ElemFields) : Option (Int × Int) :=
  match e.pathtype.getD 0 with
  | 0 => if e.bgnextn.isNone ∧ e.endextn.isNone then some (0, 0) else none
  | 2 => if e.bgnextn.isNone ∧ e.endextn.isNone then some (h, h) else none
  | 4 => some (e.bgnextn.getD 0, e.endextn.getD 0)
  | _ => none

/-- The shapes of a path on layer `l` of width `w` through `ps`. -/
def pathShapes (e : ElemFields) (l : Nat) (w : Int) (ps : List (Int × Int)) :
    Except String (List LayerRect) :=
  if w ≤ 0 ∨ w % 2 ≠ 0 then .error "PATH: width must be positive and even" else
  match pathEnds (w / 2) e with
  | none => .error "PATH: unsupported path type or extensions"
  | some (e0, e1) =>
    match pathRectsAll (w / 2) e0 e1 ps with
    | some rs => .ok (rs.map fun r => ⟨l, r⟩)
    | none => .error
        "PATH: segments must be axis-parallel and not turn back, and end segments long enough"

/-- The shapes of a finished element (none for references and text). -/
def elemShapes (e : ElemFields) : Except String (List LayerRect) :=
  match e.kind with
  | 0x08 =>
    match e.layer, e.datatype, e.xy with
    | some l, some d, some ps =>
      match rectOfPolygon ps with
      | some r => .ok [⟨layerKey l d, r⟩]
      | none => .error "BOUNDARY: not an axis-parallel rectangle"
    | _, _, _ => .error "BOUNDARY: missing LAYER, DATATYPE or XY"
  | 0x09 =>
    match e.layer, e.datatype, e.xy, e.width with
    | some l, some d, some ps, some w => pathShapes e (layerKey l d) w ps
    | _, _, _, _ => .error "PATH: missing LAYER, DATATYPE, XY or WIDTH"
  | _ => .ok []

/-- The references of a finished element (none for shapes and text). -/
def elemRefs (e : ElemFields) : Except String (List Ref) :=
  match e.kind with
  | 0x0A =>
    match e.sname, e.xy with
    | some n, some [o] => (refTrans e o).map fun t => [⟨n, t⟩]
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
      pure <| (List.range rows.toNat).flatMap fun j => (List.range cols.toNat).map fun i =>
        (⟨n, { t with off := (o.1 + i * (dc / cols) + j * (dr / rows),
          o.2 + i * (dc' / cols) + j * (dr' / rows)) }⟩ : Ref)
    | _, _, _ => .error "AREF: missing SNAME, COLROW or three XY points"
  | _ => .ok []

/-- The shapes and references of a finished element, once its required fields are there. -/
def finishElem (e : ElemFields) : Except String (List LayerRect × List Ref) := do
  if !(required e.kind).all e.seen.contains then
    throw s!"element {e.kind}: a required field is missing"
  let ss ← elemShapes e
  let rs ← elemRefs e
  pure (ss, rs)

private theorem pathShapes_proper {e : ElemFields} {l : Nat} {w : Int} {ps : List (Int × Int)}
    {ss : List LayerRect} (h : pathShapes e l w ps = .ok ss) : ∀ s ∈ ss, Proper s := by
  unfold pathShapes at h
  by_cases hw : w ≤ 0 ∨ w % 2 ≠ 0
  · simp only [hw, ↓reduceIte] at h; cases h
  · simp only [hw, ↓reduceIte] at h
    split at h
    · cases h
    · split at h
      · rename_i rs hrs
        simp only [Except.ok.injEq] at h
        subst h
        simp only [List.mem_map]
        rintro s ⟨r, hr, rfl⟩
        exact pathRectsAll_proper (by omega) hrs l r hr
      · cases h

private theorem elemShapes_proper {e : ElemFields} {ss : List LayerRect}
    (h : elemShapes e = .ok ss) : ∀ s ∈ ss, Proper s := by
  unfold elemShapes at h
  split at h
  · split at h
    · split at h
      · simp only [Except.ok.injEq] at h
        subst h
        rename_i r hr
        obtain ⟨h1, h2, -⟩ := rectOfPolygon_spec hr
        simpa [Proper] using ⟨h1, h2⟩
      · cases h
    · cases h
  · split at h
    · exact pathShapes_proper h
    · cases h
  · simp only [Except.ok.injEq] at h
    subst h
    simp

private theorem finishElem_proper {e : ElemFields} {ss : List LayerRect} {rs : List Ref}
    (h : finishElem e = .ok (ss, rs)) : ∀ s ∈ ss, Proper s := by
  unfold finishElem at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split_ifs at h
  split at h
  · cases h
  · rename_i ss' hss
    split at h
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ elemShapes_proper hss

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

/-- The grammar of the stream: where each record may come, and what it does to the state. -/
def grammarStep (st : DecodeState) (r : Record) : Except String DecodeState :=
  match st with
  | .start => if r.rtype.toNat == 0x00 then .ok .header else .error "expected HEADER"
  | .header => if r.rtype.toNat == 0x01 then .ok .bgnlib else .error "expected BGNLIB"
  | .bgnlib => if r.rtype.toNat == 0x02 then .ok .libname else .error "expected LIBNAME"
  | .libname => if r.rtype.toNat == 0x03 then .ok (.lib r.data []) else .error "expected UNITS"
  | .lib u cs =>
    match r.rtype.toNat with
    | 0x05 => .ok (.bgnstr u cs)
    | 0x04 => .ok (.done ⟨u, cs.reverse⟩)
    | _ => .error "expected BGNSTR or ENDLIB"
  | .bgnstr u cs =>
    if r.rtype.toNat == 0x06 then .ok (.str u cs ⟨stripName r.data, [], []⟩)
    else .error "expected STRNAME"
  | .str u cs c =>
    match r.rtype.toNat with
    | 0x07 => .ok (.lib u (⟨c.name, c.shapes.reverse, c.refs.reverse⟩ :: cs))
    | k =>
      if [0x08, 0x09, 0x0A, 0x0B, 0x0C].contains k then .ok (.elem u cs c { kind := k })
      else .error s!"record type {k} not supported in a structure"
  | .elem u cs c e =>
    if r.rtype.toNat == 0x11 then
      match finishElem e with
      | .ok (ss, rs) => .ok (.str u cs ⟨c.name, ss.reverse ++ c.shapes, rs.reverse ++ c.refs⟩)
      | .error m => .error m
    else (addField e r).map (.elem u cs c)
  | .done _ => .error "records after ENDLIB"

/-- One step of the decoder: the record must have the data type and length of its record type
(`Cslib.Layout.Gds.recordOk`) and come where the grammar allows it. -/
def decodeStep (st : DecodeState) (r : Record) : Except String DecodeState :=
  if !recordOk r then .error s!"record type {r.rtype.toNat}: unsupported, or bad data"
  else grammarStep st r

/-- Decode the records of a stream into a library. -/
def decode (rs : List Record) : Except String Library :=
  match rs.foldlM decodeStep .start with
  | .ok (.done l) => .ok l
  | .ok _ => .error "stream ends before ENDLIB"
  | .error m => .error m

/-- Every shape in a decoder state is proper. -/
private def StateProper : DecodeState → Prop
  | .lib _ cs | .bgnstr _ cs => ∀ c ∈ cs, ∀ s ∈ c.shapes, Proper s
  | .str _ cs c | .elem _ cs c _ => (∀ c ∈ cs, ∀ s ∈ c.shapes, Proper s) ∧ ∀ s ∈ c.shapes, Proper s
  | .done l => ∀ c ∈ l.cells, ∀ s ∈ c.shapes, Proper s
  | _ => True

private theorem grammarStep_proper {st st' : DecodeState} {r : Record} (hs : StateProper st)
    (h : grammarStep st r = .ok st') : StateProper st' := by
  cases st with
  | start | header | bgnlib =>
    simp only [grammarStep] at h
    split_ifs at h
    · cases h; trivial
  | libname =>
    simp only [grammarStep] at h
    split_ifs at h
    · cases h; simp [StateProper]
  | lib u cs =>
    simp only [grammarStep] at h
    split at h
    · cases h; exact hs
    · cases h; simpa [StateProper] using hs
    · cases h
  | bgnstr u cs =>
    simp only [grammarStep] at h
    split_ifs at h
    · cases h; exact ⟨hs, by simp⟩
  | str u cs c =>
    simp only [grammarStep] at h
    split at h
    · cases h
      obtain ⟨h1, h2⟩ := hs
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · simpa using h2
      · exact h1 c' hc'
    · split_ifs at h
      · cases h; exact hs
  | elem u cs c e =>
    simp only [grammarStep] at h
    split_ifs at h
    · split at h
      · rename_i ss rs' hf
        cases h
        refine ⟨hs.1, fun s hs' => ?_⟩
        rcases List.mem_append.1 hs' with hs' | hs'
        · exact finishElem_proper hf s (List.mem_reverse.1 hs')
        · exact hs.2 s hs'
      · cases h
    · cases ha : addField e r with
      | error m => simp [ha, Except.map] at h
      | ok e' => simp only [ha, Except.map, Except.ok.injEq] at h; subst h; exact hs
  | done l => simp [grammarStep] at h

private theorem decodeStep_proper {st st' : DecodeState} {r : Record} (hs : StateProper st)
    (h : decodeStep st r = .ok st') : StateProper st' := by
  unfold decodeStep at h
  by_cases hr : (!recordOk r) = true
  · simp only [hr, ↓reduceIte] at h; cases h
  · simp only [hr] at h; exact grammarStep_proper hs h

private theorem foldlM_proper :
    ∀ (rs : List Record) (st st' : DecodeState), StateProper st →
      rs.foldlM decodeStep st = .ok st' → StateProper st'
  | [], st, st', hs, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hs
  | r :: rs, st, st', hs, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i st1 h1
      exact foldlM_proper rs st1 st' (decodeStep_proper hs h1) h

/-- **Decoded shapes are proper rectangles**: every shape of a decoded library has positive
width and height (so none is an inverted, empty rectangle). -/
theorem proper_of_decode {rs : List Record} {l : Library} (h : decode rs = .ok l) :
    ∀ c ∈ l.cells, ∀ s ∈ c.shapes, Proper s := by
  unfold decode at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    rename_i l' hf
    exact foldlM_proper rs .start _ trivial hf
  · cases h
  · cases h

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
    exact List.map_congr_left fun s _ => by rw [Trans.shape_comp, Trans.shape_id]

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
quarter-turned reference to `A`. -/
private def exCells : List Cell :=
  [⟨[0x41], [⟨layerKey 1 0, ⟨0, 0, 4, 2⟩⟩], []⟩,
    ⟨[0x54], [], [⟨[0x41], ⟨true, 1, (10, 0)⟩⟩]⟩]

/-- Mirroring `[0, 4] × [0, 2]` gives `[0, 4] × [-2, 0]`; a quarter turn gives `[0, 2] × [0, 4]`;
the offset gives `[10, 12] × [0, 4]`. -/
private example :
    (flatten exCells [0x54]).toOption = some [⟨layerKey 1 0, ⟨10, 0, 12, 4⟩⟩] := by
  decide +kernel

/-- A reference to a structure defined later (or to itself) is rejected. -/
private example : (flatten [⟨[0x54], [], [⟨[0x54], .id⟩]⟩] [0x54]).toOption = none := by
  decide +kernel

/-- A path of width 2 with a right-angle turn and flush ends (path type 0): the centre line
starts and stops one unit inside the end points, and each segment box grown by the half-width
covers the corner square. -/
private example :
    pathRects 1 0 0 [(0, 0), (10, 0), (10, 10)] = some [⟨0, -1, 11, 1⟩, ⟨9, -1, 11, 10⟩] := by
  decide +kernel

/-- With ends extended by the half-width (path type 2) a short end segment is fine: the outline
is the set of points within the half-width of the centre line. -/
private example :
    pathRects 5 5 5 [(0, 0), (10, 0), (10, 2)] = some [⟨-5, -5, 15, 5⟩, ⟨5, -5, 15, 7⟩] := by
  decide +kernel

/-- A straight flush path of width 10 and length 4 (shorter than its width) is its rectangle. -/
private example : pathRectsAll 5 0 0 [(0, 0), (4, 0)] = some [⟨0, -5, 4, 5⟩] := by
  decide +kernel

/-- Rejected: flush paths whose end segment is shorter than the half-width (the flush end would
cut through the corner square or the next segment), a path that turns back, and a diagonal
segment. -/
private example :
    pathRects 10 0 0 [(0, 0), (2, 0), (100, 0)] = none ∧
      pathRects 3 0 0 [(0, 0), (1, 0), (2, 0)] = none ∧
      pathRects 5 0 0 [(0, 0), (10, 0), (10, 2)] = none ∧
      pathRects 1 1 1 [(0, 0), (10, 0), (5, 0)] = none ∧
      pathRectsAll 1 1 1 [(0, 0), (10, 10)] = none := by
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
      some [⟨layerKey 1 0, ⟨-1, 9, 1, 21⟩⟩, ⟨layerKey 1 0, ⟨-2, 0, 0, 4⟩⟩,
        ⟨layerKey 1 0, ⟨8, 0, 10, 4⟩⟩] := by
  decide +kernel

/-- The records of a library with one structure `A` holding one element: `BOUNDARY`, the
given fields, `ENDEL` with the given data. -/
private def exStream (fields : List Record) (endel : List UInt8 := []) : List Record :=
  [⟨0, 2, [2, 0x58]⟩, ⟨1, 2, List.replicate 24 0⟩, ⟨2, 6, [0x4C, 0]⟩, ⟨3, 5, List.replicate 16 0⟩,
    ⟨5, 2, List.replicate 24 0⟩, ⟨6, 6, [0x41, 0]⟩, ⟨8, 0, []⟩] ++ fields ++
    [⟨0x11, 0, endel⟩, ⟨7, 0, []⟩, ⟨4, 0, []⟩]

private def exLayer : Record := ⟨0x0D, 2, [0, 1]⟩
private def exDatatype : Record := ⟨0x0E, 2, [0, 0]⟩
private def exXY : Record := ⟨0x10, 3, encodeInt32s [0, 0, 4, 0, 4, 2, 0, 2, 0, 0]⟩

/-- The grammar checks: the boundary decodes; it is rejected with a wrong data type on `XY`,
with data on `ENDEL`, with its fields out of order or repeated, and with a field missing. -/
private example :
    (decode (exStream [exLayer, exDatatype, exXY])).toOption.isSome = true ∧
      (decode (exStream [exLayer, exDatatype, { exXY with dtype := 0 }])).toOption = none ∧
      (decode (exStream [exLayer, exDatatype, exXY] [0, 0])).toOption = none ∧
      (decode (exStream [exDatatype, exLayer, exXY])).toOption = none ∧
      (decode (exStream [exLayer, exLayer, exDatatype, exXY])).toOption = none ∧
      (decode (exStream [exLayer, exXY])).toOption = none := by
  decide +kernel

end Gds

end Cslib.Layout
