/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Weighted.Transducer
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Computability.WangTile.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Digital images via weighted finite automata and transducers

This module formalizes the quadtree multiresolution digital-image model of Culik and Kari
[CulikKari1997] (Handbook of Formal Languages, Volume 3, Chapter 10, pp. 599–616), building
directly on `Cslib.Automata.Weighted.Rep` (WFAs and length-preserving WFTs) and
`Cslib.BitString.binaryValue` / `binaryWord` (most-significant-bit binary addressing).

## Fit with III.4 picture languages and `Cslib.WangTile`

Two-dimensional picture languages (Handbook III.4) and `Cslib.WangTile.Rectangle` represent finite
pictures as rectangular maps `Fin w → Fin h → α` indexed from the southwest corner `(0, 0)` with
local neighbor constraints. Culik–Kari digital images use dyadic square domains
`Fin (2 ^ k) → Fin (2 ^ k) → F` addressed across all resolutions simultaneously by quadtree words
in `List Quadrant`, with linear/multiscale structure. We adopt the same southwest-origin coordinate
convention `Fin (2 ^ k) → Fin (2 ^ k) → F` for `render`, so every `2 ^ k × 2 ^ k` finite picture
(including projections of `Cslib.WangTile.Rectangle τ (2 ^ k) (2 ^ k)`) is realized exactly at
resolution `k` by the average-preserving WFA `repOfGrid k P`.

## Main definitions

* `Cslib.Automata.Weighted.DigitalImage.Quadrant`: the four sub-quadrants (`sw`, `nw`, `se`, `ne`,
  matching Culik–Kari digits `0, 1, 2, 3`).
* `decodeX`, `decodeY`, `pixelAddress`, `quadtreeEquiv`: bijection between length-`k` quadrant
  words and `Fin (2 ^ k) × Fin (2 ^ k)`.
* `render`: render a multiresolution image `Series F Quadrant` at resolution `2 ^ k × 2 ^ k`.
* `gridSeries`, `repOfGrid`: canonical average-preserving multiresolution completion and finite
  quadtree WFA realizing any `2 ^ k × 2 ^ k` finite picture `P`.
* `Quadrant.flipH`, `Quadrant.flipV`, `Quadrant.transpose`, `Quadrant.rot90CCW`: dihedral square
  symmetries acting on quadrant addresses.
* `rampX`, `rampY`: 2-state average-preserving WFAs for the exact horizontal and vertical linear
  gradients on `[0, 1]²`.
* `shiftLeftX`, `shiftHalfX`: 2-state length-preserving WFTs for 1-pixel cyclic shift (carry
  transducer) and cyclic half-image shift (output-balanced transducer).
* `sierpinskiDA`: 2-state `DA.FinAcc` for the bi-level Sierpiński gasket.

## Main results

* `render_shift`: word prefixing (`Rep.shift u`) corresponds to zooming into the spatial subsquare
  addressed by `u`.
* `sum_render_subsquare`, `sum_render_eq`, `render_eq_of_le`: multiresolution block-sum
  consistency, global integral invariance across resolutions, and coarser-resolution uniqueness for
  average-preserving images.
* `repOfGrid_isAveragePreserving`, `render_repOfGrid_self`, `render_repOfGrid_add`,
  `render_repOfGrid_le`, `render_repOfGrid_unique`: exact average-preserving WFA realization of
  every `2 ^ k × 2 ^ k` finite picture, with piecewise-constant upsampling and block-average
  downsampling.
* `render_flipH`, `render_flipV`, `render_transpose`, `render_rot90CCW`: exact pixel-grid action
  of dihedral symmetries via `Rep.comap`.
* `rampX_isAveragePreserving`, `render_rampX`, `rampY_isAveragePreserving`, `render_rampY`: exact
  multiresolution semantics of the 2-state linear gradient WFAs.
* `render_shiftLeftX`, `shiftHalfX_isOutputBalanced`, `render_shiftHalfX`: exact pixel-grid action
  of the 2-state carry and half-shift WFTs at every resolution.
* `render_sierpinskiDA`: exact bi-level pixel characterization (`x &&& y = 0`) of the Sierpiński
  DFA embedded as a WFA via `Rep.ofDA`.

## References

* [K. Culik II and J. Kari, *Digital Images and Formal Languages*][CulikKari1997],
  Vol. 3, Ch. 10, pp. 599–616.
-/

public section

namespace Cslib.Automata.Weighted.DigitalImage

open Finset Matrix Cslib.BitString

section Quadrant

/-- The four quadrants of a square in Culik–Kari quadtree addressing
(`sw = 0`, `nw = 1`, `se = 2`, `ne = 3`, matching southwest origin `(0, 0)`). -/
inductive Quadrant where
  /-- Bottom-left quadrant (`0`: lower x-half, lower y-half). -/
  | sw
  /-- Top-left quadrant (`1`: lower x-half, upper y-half). -/
  | nw
  /-- Bottom-right quadrant (`2`: upper x-half, lower y-half). -/
  | se
  /-- Top-right quadrant (`3`: upper x-half, upper y-half). -/
  | ne
  deriving DecidableEq, Repr

namespace Quadrant

/-- Horizontal half bit of a quadrant (`false` = west/left, `true` = east/right). -/
@[expose] def xBit : Quadrant → Bool
  | .sw | .nw => false
  | .se | .ne => true

/-- Vertical half bit of a quadrant (`false` = south/bottom, `true` = north/top). -/
@[expose] def yBit : Quadrant → Bool
  | .sw | .se => false
  | .nw | .ne => true

/-- Reconstruct a quadrant from its `(xBit, yBit)` coordinate bits. -/
@[expose] def ofBits : Bool → Bool → Quadrant
  | false, false => .sw
  | false, true => .nw
  | true, false => .se
  | true, true => .ne

@[simp] theorem xBit_ofBits (x y : Bool) : (ofBits x y).xBit = x := by
  cases x <;> cases y <;> rfl

@[simp] theorem yBit_ofBits (x y : Bool) : (ofBits x y).yBit = y := by
  cases x <;> cases y <;> rfl

@[simp] theorem ofBits_xBit_yBit (q : Quadrant) : ofBits q.xBit q.yBit = q := by
  cases q <;> rfl

/-- Equivalence between quadrants and bit pairs `(xBit, yBit)`. -/
@[expose] def equivBoolProd : Quadrant ≃ Bool × Bool where
  toFun q := (q.xBit, q.yBit)
  invFun p := ofBits p.1 p.2
  left_inv q := ofBits_xBit_yBit q
  right_inv p := Prod.ext (xBit_ofBits p.1 p.2) (yBit_ofBits p.1 p.2)

/-- Equivalence between quadrants and Culik–Kari digits `Fin 4`
(`sw ↦ 0, nw ↦ 1, se ↦ 2, ne ↦ 3`). -/
@[expose] def equivFin4 : Quadrant ≃ Fin 4 where
  toFun
    | .sw => 0
    | .nw => 1
    | .se => 2
    | .ne => 3
  invFun
    | ⟨0, _⟩ => .sw
    | ⟨1, _⟩ => .nw
    | ⟨2, _⟩ => .se
    | ⟨3, _⟩ => .ne
  left_inv q := by cases q <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Quadrant := Fintype.ofEquiv (Bool × Bool) equivBoolProd.symm

@[simp] theorem card_quadrant : Fintype.card Quadrant = 4 := by
  rw [Fintype.card_congr equivFin4]
  decide

/-- Expand a sum over `Quadrant` into its four explicit quadrant terms. -/
theorem sum_quadrant {α : Type*} [AddCommMonoid α] (f : Quadrant → α) :
    ∑ q : Quadrant, f q = f .sw + f .nw + f .se + f .ne := by
  rw [Fintype.sum_equiv equivBoolProd _ (fun p => f (ofBits p.1 p.2))
      (fun q => by simp [equivBoolProd]), Fintype.sum_prod_type]
  simp [ofBits, add_comm, add_left_comm]

/-- Horizontal reflection (`x ↦ 1 - x`) on quadrant symbols. -/
@[expose] def flipH : Equiv.Perm Quadrant where
  toFun q := ofBits (!q.xBit) q.yBit
  invFun q := ofBits (!q.xBit) q.yBit
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Vertical reflection (`y ↦ 1 - y`) on quadrant symbols. -/
@[expose] def flipV : Equiv.Perm Quadrant where
  toFun q := ofBits q.xBit (!q.yBit)
  invFun q := ofBits q.xBit (!q.yBit)
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Diagonal transposition (`(x, y) ↦ (y, x)`) on quadrant symbols. -/
@[expose] def transpose : Equiv.Perm Quadrant where
  toFun q := ofBits q.yBit q.xBit
  invFun q := ofBits q.yBit q.xBit
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

/-- Quadrant preimage map for 90° counterclockwise rotation: sends `(x, y)` to `(y, 1 - x)`. -/
@[expose] def rot90CCW : Equiv.Perm Quadrant where
  toFun q := ofBits q.yBit (!q.xBit)
  invFun q := ofBits (!q.yBit) q.xBit
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

@[simp] theorem flipH_flipH (q : Quadrant) : flipH (flipH q) = q := by cases q <;> rfl
@[simp] theorem xBit_flipH (q : Quadrant) : (flipH q).xBit = !q.xBit := by cases q <;> rfl
@[simp] theorem yBit_flipH (q : Quadrant) : (flipH q).yBit = q.yBit := by cases q <;> rfl
@[simp] theorem xBit_flipV (q : Quadrant) : (flipV q).xBit = q.xBit := by cases q <;> rfl
@[simp] theorem yBit_flipV (q : Quadrant) : (flipV q).yBit = !q.yBit := by cases q <;> rfl
@[simp] theorem xBit_transpose (q : Quadrant) : (transpose q).xBit = q.yBit := by cases q <;> rfl
@[simp] theorem yBit_transpose (q : Quadrant) : (transpose q).yBit = q.xBit := by cases q <;> rfl
@[simp] theorem xBit_rot90CCW (q : Quadrant) : (rot90CCW q).xBit = q.yBit := by cases q <;> rfl
@[simp] theorem yBit_rot90CCW (q : Quadrant) : (rot90CCW q).yBit = !q.xBit := by cases q <;> rfl

end Quadrant

end Quadrant

section Addressing

/-- Horizontal pixel coordinate decoded from a quadtree word (most significant quadrant first). -/
@[expose] def decodeX (w : List Quadrant) : ℕ :=
  binaryValue (w.map Quadrant.xBit)

/-- Vertical pixel coordinate decoded from a quadtree word (most significant quadrant first). -/
@[expose] def decodeY (w : List Quadrant) : ℕ :=
  binaryValue (w.map Quadrant.yBit)

theorem decodeX_lt (w : List Quadrant) : decodeX w < 2 ^ w.length := by
  simpa [decodeX] using binaryValue_lt_two_pow (w.map Quadrant.xBit)

theorem decodeY_lt (w : List Quadrant) : decodeY w < 2 ^ w.length := by
  simpa [decodeY] using binaryValue_lt_two_pow (w.map Quadrant.yBit)

@[simp] theorem decodeX_nil : decodeX [] = 0 := rfl
@[simp] theorem decodeY_nil : decodeY [] = 0 := rfl

theorem decodeX_cons (q : Quadrant) (w : List Quadrant) :
    decodeX (q :: w) = q.xBit.toNat * 2 ^ w.length + decodeX w := by
  simpa [decodeX] using binaryValue_cons q.xBit (w.map Quadrant.xBit)

theorem decodeY_cons (q : Quadrant) (w : List Quadrant) :
    decodeY (q :: w) = q.yBit.toNat * 2 ^ w.length + decodeY w := by
  simpa [decodeY] using binaryValue_cons q.yBit (w.map Quadrant.yBit)

theorem decodeX_append (u v : List Quadrant) :
    decodeX (u ++ v) = decodeX u * 2 ^ v.length + decodeX v := by
  simpa [decodeX] using binaryValue_append (u.map Quadrant.xBit) (v.map Quadrant.xBit)

theorem decodeY_append (u v : List Quadrant) :
    decodeY (u ++ v) = decodeY u * 2 ^ v.length + decodeY v := by
  simpa [decodeY] using binaryValue_append (u.map Quadrant.yBit) (v.map Quadrant.yBit)

theorem decodeX_snoc (w : List Quadrant) (q : Quadrant) :
    decodeX (w ++ [q]) = 2 * decodeX w + q.xBit.toNat := by
  simpa [decodeX] using binaryValue_snoc (w.map Quadrant.xBit) q.xBit

theorem decodeY_snoc (w : List Quadrant) (q : Quadrant) :
    decodeY (w ++ [q]) = 2 * decodeY w + q.yBit.toNat := by
  simpa [decodeY] using binaryValue_snoc (w.map Quadrant.yBit) q.yBit

/-- The length-`k` quadtree word addressing pixel `(x, y)` in a `2 ^ k × 2 ^ k` grid. -/
@[expose] def pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) : List Quadrant :=
  List.zipWith Quadrant.ofBits (binaryWord k x.val) (binaryWord k y.val)

@[simp] theorem length_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    (pixelAddress k x y).length = k := by
  simp [pixelAddress, length_binaryWord x.isLt, length_binaryWord y.isLt]

theorem map_xBit_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    (pixelAddress k x y).map Quadrant.xBit = binaryWord k x.val := by
  apply List.ext_getElem
  · simp [length_binaryWord x.isLt, length_pixelAddress]
  · intro i hi _
    simp [pixelAddress]

theorem map_yBit_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    (pixelAddress k x y).map Quadrant.yBit = binaryWord k y.val := by
  apply List.ext_getElem
  · simp [length_binaryWord y.isLt, length_pixelAddress]
  · intro i hi _
    simp [pixelAddress]

@[simp] theorem decodeX_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    decodeX (pixelAddress k x y) = x.val := by
  rw [decodeX, map_xBit_pixelAddress, binaryValue_binaryWord]

@[simp] theorem decodeY_pixelAddress (k : ℕ) (x y : Fin (2 ^ k)) :
    decodeY (pixelAddress k x y) = y.val := by
  rw [decodeY, map_yBit_pixelAddress, binaryValue_binaryWord]

theorem pixelAddress_decode (w : List Quadrant) :
    pixelAddress w.length ⟨decodeX w, decodeX_lt w⟩ ⟨decodeY w, decodeY_lt w⟩ = w := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have hx : binaryWord w.length (decodeX w) = w.map Quadrant.xBit := by
    simpa [decodeX] using binaryWord_binaryValue (w.map Quadrant.xBit)
  have hy : binaryWord w.length (decodeY w) = w.map Quadrant.yBit := by
    simpa [decodeY] using binaryWord_binaryValue (w.map Quadrant.yBit)
  simp [pixelAddress, hx, hy]

theorem pixelAddress_eq_of_decode_eq {w : List Quadrant} {k : ℕ} (hk : w.length = k)
    {x y : Fin (2 ^ k)} (hx : decodeX w = x.val) (hy : decodeY w = y.val) :
    w = pixelAddress k x y := by
  subst hk
  have hx' : (⟨decodeX w, decodeX_lt w⟩ : Fin (2 ^ w.length)) = x := Fin.ext hx
  have hy' : (⟨decodeY w, decodeY_lt w⟩ : Fin (2 ^ w.length)) = y := Fin.ext hy
  rw [← hx', ← hy', pixelAddress_decode]

/-- Coordinate bound for subsquares: if `a < 2 ^ m` and `b < 2 ^ d` then
`a * 2 ^ d + b < 2 ^ (m + d)`. -/
theorem subsquare_coord_lt {m d a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ d) :
    a * 2 ^ d + b < 2 ^ (m + d) := by
  rw [pow_add]
  have h1 : (a + 1) * 2 ^ d ≤ 2 ^ m * 2 ^ d := Nat.mul_le_mul_right _ ha
  linarith

/-- Concatenating a prefix `u` with a subpixel address yields the exact subsquare pixel address. -/
theorem pixelAddress_append (u : List Quadrant) (k : ℕ) (x y : Fin (2 ^ k)) :
    u ++ pixelAddress k x y =
      pixelAddress (u.length + k)
        ⟨decodeX u * 2 ^ k + x.val, subsquare_coord_lt (decodeX_lt u) x.isLt⟩
        ⟨decodeY u * 2 ^ k + y.val, subsquare_coord_lt (decodeY_lt u) y.isLt⟩ :=
  pixelAddress_eq_of_decode_eq (by simp) (by simp [decodeX_append]) (by simp [decodeY_append])

/-- The quadtree bijection between length-`k` quadrant words and the `2 ^ k × 2 ^ k` pixel grid. -/
@[expose] def quadtreeEquiv (k : ℕ) : (Fin k → Quadrant) ≃ Fin (2 ^ k) × Fin (2 ^ k) where
  toFun u :=
    (⟨decodeX (List.ofFn u), by simpa using decodeX_lt (List.ofFn u)⟩,
     ⟨decodeY (List.ofFn u), by simpa using decodeY_lt (List.ofFn u)⟩)
  invFun xy i := (pixelAddress k xy.1 xy.2)[i.val]'(by simp)
  left_inv u := by
    funext i
    have heq : List.ofFn u =
        pixelAddress k
          ⟨decodeX (List.ofFn u), by simpa using decodeX_lt (List.ofFn u)⟩
          ⟨decodeY (List.ofFn u), by simpa using decodeY_lt (List.ofFn u)⟩ :=
      pixelAddress_eq_of_decode_eq List.length_ofFn rfl rfl
    have hget := congrArg (fun l => l[i.val]?) heq.symm
    have hi : i.val < k := i.isLt
    simp only [List.getElem?_eq_getElem (by simp [hi] : i.val < (pixelAddress k _ _).length),
      List.getElem?_eq_getElem (by simp [hi] : i.val < (List.ofFn u).length),
      Option.some.injEq, List.getElem_ofFn] at hget
    exact hget
  right_inv xy := by
    have hofFn : List.ofFn (fun i : Fin k => (pixelAddress k xy.1 xy.2)[i.val]'(by simp)) =
        pixelAddress k xy.1 xy.2 :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    exact Prod.ext (Fin.ext (by simp [hofFn])) (Fin.ext (by simp [hofFn]))

theorem ofFn_quadtreeEquiv_symm (k : ℕ) (xy : Fin (2 ^ k) × Fin (2 ^ k)) :
    List.ofFn ((quadtreeEquiv k).symm xy) = pixelAddress k xy.1 xy.2 :=
  List.ext_getElem (by simp) fun i _ _ => by simp [quadtreeEquiv]

private theorem binaryValue_map_not (w : List Bool) :
    binaryValue (w.map (!·)) + binaryValue w + 1 = 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton w b ih =>
    rw [List.map_append, List.map_singleton, binaryValue_snoc, binaryValue_snoc,
      List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] <;>
      omega

/-- Complement bound for reflected pixel coordinates: `2 ^ k - 1 - x < 2 ^ k`. -/
theorem decode_sub_lt {k : ℕ} (x : Fin (2 ^ k)) : 2 ^ k - 1 - x.val < 2 ^ k := by
  have := Nat.two_pow_pos k
  omega

end Addressing

section Rendering

variable {F : Type*} [CommRing F]

/-- Render a multiresolution image `f : Series F Quadrant` at resolution `2 ^ k × 2 ^ k`
as a southwest-indexed finite pixel grid `Fin (2 ^ k) → Fin (2 ^ k) → F`. -/
@[expose] def render (f : Series F Quadrant) (k : ℕ) : Fin (2 ^ k) → Fin (2 ^ k) → F :=
  fun x y => f (pixelAddress k x y)

/-- Zooming into subsquare `u` via `Rep.shift u` renders the corresponding `2 ^ k × 2 ^ k`
sub-block of the `2 ^ (u.length + k) × 2 ^ (u.length + k)` image. -/
theorem render_shift {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (u : List Quadrant)
    (k : ℕ) (x y : Fin (2 ^ k)) :
    render (r.shift u).series k x y =
      render r.series (u.length + k)
        ⟨decodeX u * 2 ^ k + x.val, subsquare_coord_lt (decodeX_lt u) x.isLt⟩
        ⟨decodeY u * 2 ^ k + y.val, subsquare_coord_lt (decodeY_lt u) y.isLt⟩ := by
  rw [render, Rep.shift_series, pixelAddress_append, render]

/-- **Multiresolution block-sum consistency** ([CulikKari1997]): for an average-preserving
image `f`, summing the `2 ^ d × 2 ^ d` subpixels of `(x, y)` at resolution `j + d` yields
`4 ^ d * render f j x y`. -/
theorem sum_render_subsquare {f : Series F Quadrant} (hf : f.IsAveragePreserving)
    (j d : ℕ) (x y : Fin (2 ^ j)) :
    ∑ dx : Fin (2 ^ d), ∑ dy : Fin (2 ^ d),
        render f (j + d)
          ⟨x.val * 2 ^ d + dx.val, subsquare_coord_lt x.isLt dx.isLt⟩
          ⟨y.val * 2 ^ d + dy.val, subsquare_coord_lt y.isLt dy.isLt⟩ =
      (4 : F) ^ d * render f j x y := by
  have h := hf.sum_append_ofFn (pixelAddress j x y) d
  rw [Quadrant.card_quadrant, Nat.cast_ofNat] at h
  rw [render, ← h]
  symm
  refine (Fintype.sum_equiv (quadtreeEquiv d) _
    (fun p : Fin (2 ^ d) × Fin (2 ^ d) =>
      render f (j + d)
        ⟨x.val * 2 ^ d + p.1.val, subsquare_coord_lt x.isLt p.1.isLt⟩
        ⟨y.val * 2 ^ d + p.2.val, subsquare_coord_lt y.isLt p.2.isLt⟩)
    fun u => ?_).trans (Fintype.sum_prod_type _)
  have h1 := pixelAddress_append (pixelAddress j x y) d (quadtreeEquiv d u).1 (quadtreeEquiv d u).2
  have hofFn : List.ofFn u = pixelAddress d (quadtreeEquiv d u).1 (quadtreeEquiv d u).2 := by
    have := ofFn_quadtreeEquiv_symm d (quadtreeEquiv d u)
    simpa using this
  rw [render, hofFn, h1]
  congr 1
  apply pixelAddress_eq_of_decode_eq (by simp) (by simp) (by simp)

/-- **Global integral invariance** ([CulikKari1997]): the sum of all `4 ^ k` pixels of an
average-preserving image at resolution `k` equals `4 ^ k * f []`. -/
theorem sum_render_eq {f : Series F Quadrant} (hf : f.IsAveragePreserving) (k : ℕ) :
    ∑ x : Fin (2 ^ k), ∑ y : Fin (2 ^ k), render f k x y = (4 : F) ^ k * f [] := by
  have h := sum_render_subsquare hf 0 k ⟨0, by decide⟩ ⟨0, by decide⟩
  simpa [render, pixelAddress] using h

/-- **Coarser-resolution uniqueness**: over an integral domain with `(2 : K) ≠ 0`, two
average-preserving images that agree at resolution `k` agree at every coarser resolution
`j ≤ k`. -/
theorem render_eq_of_le {K : Type*} [CommRing K] [IsDomain K] [NeZero (2 : K)]
    {f g : Series K Quadrant} (hf : f.IsAveragePreserving) (hg : g.IsAveragePreserving)
    {j k : ℕ} (hjk : j ≤ k) (hk : render f k = render g k) :
    render f j = render g j := by
  have h4 : (Fintype.card Quadrant : K) ≠ 0 := by
    rw [Quadrant.card_quadrant]
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    have h4eq : ((4 : ℕ) : K) = (2 : K) * (2 : K) := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have : NeZero (Fintype.card Quadrant : K) := ⟨h4⟩
  funext x y
  refine hf.eq_of_eq_on_length hg (k := k) (fun u hu => ?_) (by simp [hjk])
  have hx : decodeX u < 2 ^ k := hu ▸ decodeX_lt u
  have hy : decodeY u < 2 ^ k := hu ▸ decodeY_lt u
  have hu' : u = pixelAddress k ⟨decodeX u, hx⟩ ⟨decodeY u, hy⟩ :=
    pixelAddress_eq_of_decode_eq hu rfl rfl
  rw [hu']
  exact congrFun (congrFun hk ⟨decodeX u, hx⟩) ⟨decodeY u, hy⟩

private theorem binaryValue_map_not_binaryWord {k : ℕ} (x : Fin (2 ^ k)) :
    binaryValue ((binaryWord k x.val).map (!·)) = 2 ^ k - 1 - x.val := by
  have h := binaryValue_map_not (binaryWord k x.val)
  rw [length_binaryWord x.isLt, binaryValue_binaryWord] at h
  omega

/-- Generic helper relating `Rep.comap σ` on rendered grids to coordinate transformations. -/
private theorem render_comap_eq {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q)
    (σ : Quadrant → Quadrant) (k : ℕ) (x y x' y' : Fin (2 ^ k))
    (hx : decodeX ((pixelAddress k x y).map σ) = x'.val)
    (hy : decodeY ((pixelAddress k x y).map σ) = y'.val) :
    render (r.comap σ).series k x y = render r.series k x' y' := by
  rw [render, Rep.comap_series, render, pixelAddress_eq_of_decode_eq (by simp) hx hy]

/-- Horizontal reflection on rendered pixels via `Rep.comap Quadrant.flipH`. -/
theorem render_flipH {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (k : ℕ) (x y : Fin (2 ^ k)) :
    render (r.comap Quadrant.flipH).series k x y =
      render r.series k ⟨2 ^ k - 1 - x.val, decode_sub_lt x⟩ y :=
  render_comap_eq r Quadrant.flipH k x y _ y
    (by
      simp only [← binaryValue_map_not_binaryWord x, ← map_xBit_pixelAddress k x y, decodeX,
        List.map_map, Function.comp_def, Quadrant.xBit_flipH])
    (by
      simp [decodeY, List.map_map, Function.comp_def, map_yBit_pixelAddress,
        binaryValue_binaryWord])

/-- Vertical reflection on rendered pixels via `Rep.comap Quadrant.flipV`. -/
theorem render_flipV {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (k : ℕ) (x y : Fin (2 ^ k)) :
    render (r.comap Quadrant.flipV).series k x y =
      render r.series k x ⟨2 ^ k - 1 - y.val, decode_sub_lt y⟩ :=
  render_comap_eq r Quadrant.flipV k x y x _
    (by
      simp [decodeX, List.map_map, Function.comp_def, map_xBit_pixelAddress,
        binaryValue_binaryWord])
    (by
      simp only [← binaryValue_map_not_binaryWord y, ← map_yBit_pixelAddress k x y, decodeY,
        List.map_map, Function.comp_def, Quadrant.yBit_flipV])

/-- Transposition on rendered pixels via `Rep.comap Quadrant.transpose`. -/
theorem render_transpose {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (k : ℕ)
    (x y : Fin (2 ^ k)) :
    render (r.comap Quadrant.transpose).series k x y = render r.series k y x :=
  render_comap_eq r Quadrant.transpose k x y y x
    (by
      simp [decodeX, List.map_map, Function.comp_def, map_yBit_pixelAddress,
        binaryValue_binaryWord])
    (by
      simp [decodeY, List.map_map, Function.comp_def, map_xBit_pixelAddress,
        binaryValue_binaryWord])

/-- 90° counterclockwise rotation on rendered pixels via `Rep.comap Quadrant.rot90CCW`:
pixel `(x, y)` in the rotated image samples `(y, 2 ^ k - 1 - x)` of the original image. -/
theorem render_rot90CCW {Q : Type*} [Fintype Q] (r : Rep F Quadrant Q) (k : ℕ)
    (x y : Fin (2 ^ k)) :
    render (r.comap Quadrant.rot90CCW).series k x y =
      render r.series k y ⟨2 ^ k - 1 - x.val, decode_sub_lt x⟩ :=
  render_comap_eq r Quadrant.rot90CCW k x y y _
    (by
      simp [decodeX, List.map_map, Function.comp_def, map_yBit_pixelAddress,
        binaryValue_binaryWord])
    (by
      simp only [← binaryValue_map_not_binaryWord x, ← map_xBit_pixelAddress k x y, decodeY,
        List.map_map, Function.comp_def, Quadrant.yBit_rot90CCW])

end Rendering

section FiniteGridRealization

variable {K : Type*} [Field K]

/-- Nodes of the full depth-`k` quadtree: resolution level `j ≤ k` paired with pixel `(x, y)`. -/
abbrev GridState (k : ℕ) : Type :=
  Σ j : Fin (k + 1), Fin (2 ^ j.val) × Fin (2 ^ j.val)

/-- Root node (depth `0`, pixel `(0, 0)`) of the depth-`k` quadtree. -/
private def rootGridState (k : ℕ) : GridState k :=
  ⟨⟨0, Nat.zero_lt_succ k⟩, (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)⟩

private theorem gridState_eq {k : ℕ} {j₁ j₂ : Fin (k + 1)} (hj : j₁ = j₂)
    {p₁ : Fin (2 ^ j₁.val) × Fin (2 ^ j₁.val)}
    {p₂ : Fin (2 ^ j₂.val) × Fin (2 ^ j₂.val)}
    (hx : p₁.1.val = p₂.1.val) (hy : p₁.2.val = p₂.2.val) :
    (⟨j₁, p₁⟩ : GridState k) = ⟨j₂, p₂⟩ := by
  subst hj
  exact congrArg (Sigma.mk j₁) (Prod.ext (Fin.ext hx) (Fin.ext hy))

/-- Deterministic quadtree transition: descend into child quadrant `q` below depth `k`, and
self-loop at depth-`k` leaves. -/
private def stepGridState {k : ℕ} (s : GridState k) (q : Quadrant) : GridState k :=
  match s with
  | ⟨j, (x, y)⟩ =>
    if hj : j.val < k then
      ⟨⟨j.val + 1, Nat.succ_lt_succ hj⟩,
        (⟨2 * x.val + q.xBit.toNat, by
          have := x.isLt
          rw [pow_succ']
          cases q.xBit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩,
         ⟨2 * y.val + q.yBit.toNat, by
          have := y.isLt
          rw [pow_succ']
          cases q.yBit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩)⟩
    else
      ⟨j, (x, y)⟩

/-- Evaluate a `2 ^ k × 2 ^ k` grid on a length-`k` quadrant word (and `0` on other lengths). -/
private def evalGrid (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) (w : List Quadrant) : K :=
  if h : w.length = k then
    P ⟨decodeX w, h ▸ decodeX_lt w⟩ ⟨decodeY w, h ▸ decodeY_lt w⟩
  else 0

private theorem evalGrid_of_length {k : ℕ} (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {w : List Quadrant} (hw : w.length = k) :
    evalGrid k P w = P ⟨decodeX w, hw ▸ decodeX_lt w⟩ ⟨decodeY w, hw ▸ decodeY_lt w⟩ := by
  simp [evalGrid, hw]

/-- Canonical multiresolution completion of a finite `2 ^ k × 2 ^ k` picture `P`: words of length
`≥ k` read their length-`k` prefix (piecewise-constant upsampling), and words of length `< k`
average over their length-`k` extensions (block-average downsampling). -/
def gridSeries (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) : Series K Quadrant :=
  fun w =>
    if k ≤ w.length then
      evalGrid k P (w.take k)
    else
      ((4 : K) ^ (k - w.length))⁻¹ *
        ∑ v : Fin (k - w.length) → Quadrant, evalGrid k P (w ++ List.ofFn v)

/-- On words of length `≥ k`, `gridSeries k P` evaluates `P` at the length-`k` prefix. -/
theorem gridSeries_of_le_length (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {w : List Quadrant} (hw : k ≤ w.length) :
    gridSeries k P w =
      P ⟨decodeX (w.take k), by simpa [List.length_take_of_le hw] using decodeX_lt (w.take k)⟩
        ⟨decodeY (w.take k), by simpa [List.length_take_of_le hw] using decodeY_lt (w.take k)⟩ := by
  simp only [gridSeries, hw, ↓reduceIte, evalGrid_of_length P (List.length_take_of_le hw)]

/-- Finite quadtree WFA realizing a `2 ^ k × 2 ^ k` picture `P` at resolution `k`, with
piecewise-constant upsampling and block-average downsampling. -/
def repOfGrid (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    Rep K Quadrant (GridState k) where
  lam s := if s = rootGridState k then 1 else 0
  mu q := Matrix.of fun s s' => if stepGridState s q = s' then 1 else 0
  gam := fun ⟨j, (x, y)⟩ => gridSeries k P (pixelAddress j.val x y)

private theorem repOfGrid_tail (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    (w : List Quadrant) (s : GridState k) :
    (repOfGrid k P).tail w s = (repOfGrid k P).gam (w.foldl stepGridState s) := by
  induction w generalizing s with
  | nil => rfl
  | cons q w ih =>
    rw [Rep.tail]
    simp only [Matrix.mulVec, dotProduct, ih]
    simp only [repOfGrid, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, List.foldl_cons]

private theorem foldl_stepGridState_of_le (k : ℕ) (w : List Quadrant) (hw : w.length ≤ k) :
    w.foldl stepGridState (rootGridState k) =
      ⟨⟨w.length, Nat.lt_succ_of_le hw⟩,
        (⟨decodeX w, decodeX_lt w⟩, ⟨decodeY w, decodeY_lt w⟩)⟩ := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w q ih =>
    have hw' : w.length < k := by simp at hw; omega
    rw [List.foldl_append, ih (le_of_lt hw'), List.foldl_cons, List.foldl_nil, stepGridState]
    simp only [hw', ↓reduceDIte]
    exact gridState_eq (Fin.ext (by simp)) (by simp [decodeX_snoc]) (by simp [decodeY_snoc])

private theorem foldl_stepGridState_leaf {k : ℕ} (s : GridState k) (hs : s.1.val = k)
    (w : List Quadrant) : w.foldl stepGridState s = s := by
  rcases s with ⟨j, x, y⟩
  dsimp only at hs
  induction w with
  | nil => rfl
  | cons q w ih =>
    have hnot : ¬ j.val < k := by omega
    rw [List.foldl_cons, stepGridState]
    simp only [hnot, ↓reduceDIte, ih]

/-- `repOfGrid k P` realizes `gridSeries k P` on every quadtree word `w`. -/
theorem repOfGrid_series (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) (w : List Quadrant) :
    (repOfGrid k P).series w = gridSeries k P w := by
  rw [Rep.series]
  simp only [dotProduct, repOfGrid_tail]
  simp only [repOfGrid, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases hk : k ≤ w.length
  · have hsplit : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
    have hlen : (w.take k).length = k := List.length_take_of_le hk
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, foldl_stepGridState_of_le k (w.take k) (le_of_eq hlen),
      foldl_stepGridState_leaf _ hlen]
    have haddr : pixelAddress (w.take k).length ⟨decodeX (w.take k), decodeX_lt _⟩
        ⟨decodeY (w.take k), decodeY_lt _⟩ = w.take k := pixelAddress_decode (w.take k)
    rw [haddr, gridSeries, gridSeries]
    simp only [hlen, le_refl, hk, ↓reduceIte, List.take_of_length_le (le_of_eq hlen)]
  · rw [foldl_stepGridState_of_le k w (by omega), pixelAddress_decode]

/-- Unified formula for `gridSeries k P u` whenever `u.length ≤ k`. -/
private theorem gridSeries_of_le (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    (u : List Quadrant) (hu : u.length ≤ k) :
    gridSeries k P u =
      ((4 : K) ^ (k - u.length))⁻¹ *
        ∑ v : Fin (k - u.length) → Quadrant, evalGrid k P (u ++ List.ofFn v) := by
  by_cases hk : k ≤ u.length
  · have hsub : k - u.length = 0 := by omega
    rw [gridSeries]
    simp only [hk, ↓reduceIte]
    generalize hm : k - u.length = m
    obtain rfl : m = 0 := hm ▸ hsub
    simp [List.take_of_length_le hu]
  · rw [gridSeries]
    simp only [hk, ↓reduceIte]

/-- On words of length `≤ k`, `gridSeries k P` averages `P` over all length-`k` extensions. -/
theorem gridSeries_of_length_le (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {w : List Quadrant} (hw : w.length ≤ k) :
    gridSeries k P w =
      ((4 : K) ^ (k - w.length))⁻¹ *
        ∑ v : Fin (k - w.length) → Quadrant,
          P ⟨decodeX (w ++ List.ofFn v),
              by simpa [Nat.add_sub_of_le hw] using decodeX_lt (w ++ List.ofFn v)⟩
            ⟨decodeY (w ++ List.ofFn v),
              by simpa [Nat.add_sub_of_le hw] using decodeY_lt (w ++ List.ofFn v)⟩ := by
  rw [gridSeries_of_le k P w hw]
  congr 1
  exact Finset.sum_congr rfl fun v _ => evalGrid_of_length P (by simp; omega)

/-- The canonical multiresolution completion `gridSeries k P` is average-preserving whenever
`(2 : K) ≠ 0`. -/
theorem gridSeries_isAveragePreserving [NeZero (2 : K)]
    (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    (gridSeries k P).IsAveragePreserving := by
  intro w
  rw [Quadrant.card_quadrant]
  by_cases hk : k ≤ w.length
  · have hsum : ∑ q : Quadrant, gridSeries k P (w ++ [q]) =
        ∑ _ : Quadrant, evalGrid k P (w.take k) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      have hlen : k ≤ (w ++ [q]).length := by simp; omega
      simp only [gridSeries, hlen, ↓reduceIte, List.take_append_of_le_length hk]
    rw [hsum]
    simp only [gridSeries, hk, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Quadrant.card_quadrant, nsmul_eq_mul]
  · push Not at hk
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have hsub : k - w.length = (k - (w.length + 1)) + 1 := by omega
    have hsum : ∑ q : Quadrant, gridSeries k P (w ++ [q]) =
        ((4 : K) ^ (k - (w.length + 1)))⁻¹ *
          ∑ q : Quadrant, ∑ v : Fin (k - (w.length + 1)) → Quadrant,
            evalGrid k P ((w ++ [q]) ++ List.ofFn v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hle : (w ++ [q]).length ≤ k := by simp; omega
      have hlen' : k - (w ++ [q]).length = k - (w.length + 1) := by simp
      rw [gridSeries_of_le k P (w ++ [q]) hle, hlen']
    rw [hsum, gridSeries_of_le k P w (le_of_lt hk), ← mul_assoc]
    have hpow : ((4 : ℕ) : K) * ((4 : K) ^ (k - w.length))⁻¹ =
        ((4 : K) ^ (k - (w.length + 1)))⁻¹ := by
      push_cast
      rw [hsub, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ h4, one_mul]
    rw [hpow]
    congr 1
    generalize hm : k - w.length = m
    obtain rfl : m = (k - (w.length + 1)) + 1 := hm ▸ hsub
    symm
    refine (Fintype.sum_equiv
      (Fin.consEquiv fun _ : Fin ((k - (w.length + 1)) + 1) => Quadrant).symm
      _ (fun x : Quadrant × (Fin (k - (w.length + 1)) → Quadrant) =>
          evalGrid k P ((w ++ [x.1]) ++ List.ofFn x.2))
      (fun v => by
        rw [List.ofFn_succ, List.append_assoc, List.singleton_append]; rfl)).trans
      (Fintype.sum_prod_type _)

/-- **`repOfGrid k P` is average-preserving** ([CulikKari1997]): every state of the finite
quadtree WFA satisfies the eigenvalue-4 condition `∑ q, mu q *ᵥ gam = 4 • gam`. -/
theorem repOfGrid_isAveragePreserving [NeZero (2 : K)]
    (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    (repOfGrid k P).IsAveragePreserving := by
  ext ⟨j, x, y⟩
  simp only [repOfGrid, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.val < k
  · have hstep : ∀ q : Quadrant,
        (fun ⟨j', (x', y')⟩ => gridSeries k P (pixelAddress j'.val x' y'))
            (stepGridState ⟨j, (x, y)⟩ q) =
          gridSeries k P (pixelAddress j.val x y ++ [q]) := fun q => by
      rw [stepGridState, dite_eq_left_of_eq_true (eq_true hj)]
      dsimp only
      congr 1
      symm
      apply pixelAddress_eq_of_decode_eq (by simp) (by simp [decodeX_snoc]) (by simp [decodeY_snoc])
    simp_rw [hstep]
    exact gridSeries_isAveragePreserving k P (pixelAddress j.val x y)
  · have hstep : ∀ q : Quadrant,
        (fun ⟨j', (x', y')⟩ => gridSeries k P (pixelAddress j'.val x' y'))
            (stepGridState ⟨j, (x, y)⟩ q) =
          gridSeries k P (pixelAddress j.val x y) := fun q => by
      rw [stepGridState, dite_eq_right_of_eq_false (eq_false hj)]
    simp_rw [hstep]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Exact finite-picture realization**: `repOfGrid k P` renders identically to `P` at
resolution `k`. -/
theorem render_repOfGrid_self (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    render (repOfGrid k P).series k = P := by
  funext x y
  rw [render, repOfGrid_series, gridSeries]
  simp only [length_pixelAddress, le_refl, ↓reduceIte, List.take_of_length_le]
  rw [evalGrid_of_length P (length_pixelAddress k x y)]
  congr 1
  · exact Fin.ext (decodeX_pixelAddress k x y)
  · exact Fin.ext (decodeY_pixelAddress k x y)

/-- **Piecewise-constant upsampling**: at any finer resolution `k + d`, `repOfGrid k P` replicates
each pixel of `P` across its `2 ^ d × 2 ^ d` sub-block. -/
theorem render_repOfGrid_add (k d : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    (x y : Fin (2 ^ (k + d))) :
    render (repOfGrid k P).series (k + d) x y =
      P ⟨x.val / 2 ^ d,
          by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← pow_add]; exact x.isLt⟩
        ⟨y.val / 2 ^ d,
          by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← pow_add]; exact y.isLt⟩ := by
  rw [render, repOfGrid_series, gridSeries]
  have hle : k ≤ (pixelAddress (k + d) x y).length := by simp
  simp only [hle, ↓reduceIte]
  rw [evalGrid_of_length P (List.length_take_of_le hle)]
  have hdiv : ∀ (w : List Bool), w.length = k + d →
      binaryValue (w.take k) = binaryValue w / 2 ^ d := fun w hw => by
    have hsplit : binaryValue w = binaryValue (w.take k ++ w.drop k) :=
      congrArg binaryValue (List.take_append_drop k w).symm
    have hdrop_len : (w.drop k).length = d := by simp [hw]
    have hdrop_lt : binaryValue (w.drop k) < 2 ^ d := hdrop_len ▸ binaryValue_lt_two_pow (w.drop k)
    rw [hsplit, binaryValue_append, hdrop_len, mul_comm, Nat.mul_add_div (Nat.two_pow_pos d),
      Nat.div_eq_of_lt hdrop_lt, add_zero]
  congr 1
  · refine Fin.ext ?_
    change decodeX ((pixelAddress (k + d) x y).take k) = x.val / 2 ^ d
    rw [decodeX, List.map_take, map_xBit_pixelAddress,
      hdiv _ (length_binaryWord x.isLt), binaryValue_binaryWord]
  · refine Fin.ext ?_
    change decodeY ((pixelAddress (k + d) x y).take k) = y.val / 2 ^ d
    rw [decodeY, List.map_take, map_yBit_pixelAddress,
      hdiv _ (length_binaryWord y.isLt), binaryValue_binaryWord]

/-- **Block-average downsampling**: at any coarser resolution `j ≤ k`, `repOfGrid k P` yields the
exact arithmetic mean of the corresponding `2 ^ (k - j) × 2 ^ (k - j)` block of `P`. -/
theorem render_repOfGrid_le [NeZero (2 : K)] (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {j : ℕ} (hjk : j ≤ k) (x y : Fin (2 ^ j)) :
    render (repOfGrid k P).series j x y =
      ((4 : K) ^ (k - j))⁻¹ *
        ∑ dx : Fin (2 ^ (k - j)), ∑ dy : Fin (2 ^ (k - j)),
          P ⟨x.val * 2 ^ (k - j) + dx.val, by
              have := subsquare_coord_lt x.isLt dx.isLt; rwa [Nat.add_sub_of_le hjk] at this⟩
            ⟨y.val * 2 ^ (k - j) + dy.val, by
              have := subsquare_coord_lt y.isLt dy.isLt; rwa [Nat.add_sub_of_le hjk] at this⟩ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4pow : (4 : K) ^ (k - j) ≠ 0 :=
    pow_ne_zero _ (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)
  have hsub := sum_render_subsquare (repOfGrid_isAveragePreserving k P).series j (k - j) x y
  have heq : j + (k - j) = k := Nat.add_sub_of_le hjk
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h4pow, ← hsub]
  refine Finset.sum_congr rfl fun dx _ => Finset.sum_congr rfl fun dy _ => ?_
  have hself := congrFun (congrFun (render_repOfGrid_self k P)
    ⟨x.val * 2 ^ (k - j) + dx.val, by have := subsquare_coord_lt x.isLt dx.isLt; rwa [heq] at this⟩)
    ⟨y.val * 2 ^ (k - j) + dy.val, by have := subsquare_coord_lt y.isLt dy.isLt; rwa [heq] at this⟩
  rw [← hself]
  simp only [render]
  congr 1
  apply pixelAddress_eq_of_decode_eq (by simp [heq]) (by simp) (by simp)

/-- **Uniqueness of coarser resolutions**: any average-preserving multiresolution image matching
`P` at resolution `k` agrees with `(repOfGrid k P).series` at every coarser resolution `j ≤ k`. -/
theorem render_repOfGrid_unique [NeZero (2 : K)] (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    {f : Series K Quadrant} (hf : f.IsAveragePreserving) (hfk : render f k = P)
    {j : ℕ} (hjk : j ≤ k) :
    render f j = render (repOfGrid k P).series j :=
  render_eq_of_le hf (repOfGrid_isAveragePreserving k P).series hjk
    (hfk.trans (render_repOfGrid_self k P).symm)

end FiniteGridRealization

section ExamplesAndTransformations

section Ramp

variable {K : Type*} [Field K]

/-- Two-state WFA for the horizontal linear gradient `x` on `[0, 1]²` ([CulikKari1997]).
State `false` represents the constant image `1`; state `true` represents the linear ramp `x`. -/
@[expose] def rampX : Rep K Quadrant Bool where
  lam b := if b then 1 else 0
  mu q := Matrix.of fun b b' =>
    match b, b' with
    | false, false => 1
    | false, true => 0
    | true, false => if q.xBit then (2 : K)⁻¹ else 0
    | true, true => (2 : K)⁻¹
  gam b := if b then (2 : K)⁻¹ else 1

/-- `rampX` is average-preserving over any field of characteristic `≠ 2`. -/
theorem rampX_isAveragePreserving [NeZero (2 : K)] : (rampX (K := K)).IsAveragePreserving := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  ext b
  simp only [Finset.sum_apply, Quadrant.sum_quadrant, rampX, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul, Quadrant.card_quadrant]
  cases b <;> simp [Quadrant.xBit] <;> field_simp <;> ring

private theorem rampX_tail_false (w : List Quadrant) : (rampX (K := K)).tail w false = 1 := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rw [Rep.tail]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, ih]
    simp [rampX]

private theorem rampX_tail_true [NeZero (2 : K)] (w : List Quadrant) :
    (rampX (K := K)).tail w true = (2 * (decodeX w : K) + 1) / (2 : K) ^ (w.length + 1) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  induction w with
  | nil => simp [Rep.tail, rampX, decodeX, binaryValue]
  | cons q w ih =>
    rw [Rep.tail]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, rampX_tail_false, ih]
    simp only [rampX, Matrix.of_apply, mul_one, List.length_cons, decodeX_cons]
    cases q.xBit <;> simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte,
      Bool.false_eq_true, zero_mul, one_mul, zero_add, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat] <;> field_simp <;> ring

/-- Exact pixel-midpoint rendering of `rampX` at every resolution `k`. -/
theorem render_rampX [NeZero (2 : K)] (k : ℕ) (x y : Fin (2 ^ k)) :
    render (rampX (K := K)).series k x y = (2 * (x.val : K) + 1) / (2 : K) ^ (k + 1) := by
  rw [render, Rep.series]
  simp only [dotProduct, Fintype.sum_bool, rampX_tail_true, decodeX_pixelAddress,
    length_pixelAddress]
  simp [rampX]

/-- Two-state WFA for the vertical linear gradient `y` on `[0, 1]²`, obtained by transposing
`rampX` via `Rep.comap Quadrant.transpose`. -/
@[expose] def rampY : Rep K Quadrant Bool :=
  (rampX (K := K)).comap Quadrant.transpose

/-- `rampY` is average-preserving over any field of characteristic `≠ 2`. -/
theorem rampY_isAveragePreserving [NeZero (2 : K)] : (rampY (K := K)).IsAveragePreserving :=
  rampX_isAveragePreserving.comap_equiv Quadrant.transpose

/-- Exact pixel-midpoint rendering of `rampY` at every resolution `k`. -/
theorem render_rampY [NeZero (2 : K)] (k : ℕ) (x y : Fin (2 ^ k)) :
    render (rampY (K := K)).series k x y = (2 * (y.val : K) + 1) / (2 : K) ^ (k + 1) := by
  rw [rampY, render_transpose, render_rampX]

end Ramp

section Shifts

variable {F : Type*} [CommRing F]

/-- Two-state carry WFT ([CulikKari1997]) shifting a `2 ^ k × 2 ^ k` image cyclically left
by 1 pixel (`(x, y) ↦ ((x + 1) % 2 ^ k, y)`). State `c : Bool` tracks the carry out of the current
bit position. -/
@[expose] def shiftLeftX : Rep F (Quadrant × Quadrant) Bool where
  lam _ := 1
  mu ab := Matrix.of fun cOut cIn =>
    if ab.1.yBit = ab.2.yBit ∧ ab.2.xBit.toNat + cIn.toNat = ab.1.xBit.toNat + 2 * cOut.toNat
    then 1 else 0
  gam c := if c then 1 else 0

private lemma bit_carry_iff {m : ℕ} (hm : 0 < m) (a b cOut cIn : Bool) {u v : ℕ}
    (hcarry : v + 1 = u + cIn.toNat * m) :
    b.toNat * m + v + 1 = a.toNat * m + u + cOut.toNat * (2 * m) ↔
      b.toNat + cIn.toNat = a.toNat + 2 * cOut.toNat := by
  have hL : b.toNat * m + v + 1 = (b.toNat + cIn.toNat) * m + u := by
    rw [Nat.add_assoc, hcarry]; ring
  have hR : a.toNat * m + u + cOut.toNat * (2 * m) = (a.toNat + 2 * cOut.toNat) * m + u := by ring
  rw [hL, hR, Nat.add_right_cancel_iff]
  exact ⟨fun h => Nat.mul_right_cancel hm h, fun h => by rw [h]⟩

private theorem shiftLeftX_tail {u v : List Quadrant} (hlen : u.length = v.length) (cOut : Bool) :
    (shiftLeftX (F := F)).tail (u.zip v) cOut =
      if decodeY u = decodeY v ∧ decodeX v + 1 = decodeX u + cOut.toNat * 2 ^ v.length
      then 1 else 0 := by
  induction u generalizing v cOut with
  | nil =>
    cases v with
    | nil => cases cOut <;> simp [Rep.tail, shiftLeftX]
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      rw [List.zip_cons_cons, Rep.tail]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, ih hlen']
      simp only [shiftLeftX, Matrix.of_apply, decodeX_cons, decodeY_cons, hlen', List.length_cons,
        pow_succ']
      have huX := hlen' ▸ decodeX_lt u
      have hvX := decodeX_lt v
      have huY := hlen' ▸ decodeY_lt u
      have hvY := decodeY_lt v
      have hyiff : a.yBit.toNat * 2 ^ v.length + decodeY u =
          b.yBit.toNat * 2 ^ v.length + decodeY v ↔ a.yBit = b.yBit ∧ decodeY u = decodeY v := by
        cases a.yBit <;> cases b.yBit <;>
          simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, Bool.true_eq_false,
            false_and, true_and, iff_false] <;> omega
      simp only [hyiff]
      by_cases hy : a.yBit = b.yBit ∧ decodeY u = decodeY v
      · rcases hy with ⟨hy1, hy2⟩
        simp only [hy1, hy2, true_and, and_self, Bool.toNat_true, Bool.toNat_false,
          one_mul, zero_mul, add_zero]
        have hpos : 0 < 2 ^ v.length := Nat.two_pow_pos v.length
        by_cases h1 : decodeX v + 1 = decodeX u + 2 ^ v.length
        · have h0 : decodeX u + 2 ^ v.length ≠ decodeX u := by omega
          have hiff := bit_carry_iff hpos a.xBit b.xBit cOut true (by simpa using h1)
          simp only [Bool.toNat_true] at hiff
          simp only [hiff, h1, h0, ↓reduceIte, mul_one, mul_zero, add_zero]
        · by_cases h0 : decodeX v + 1 = decodeX u
          · have h1' : decodeX u ≠ decodeX u + 2 ^ v.length := by omega
            have hiff := bit_carry_iff hpos a.xBit b.xBit cOut false (by simpa using h0)
            simp only [Bool.toNat_false, add_zero] at hiff
            simp only [hiff, h0, h1', ↓reduceIte, mul_one, mul_zero, zero_add]
          · have hfalse :
                ¬ (b.xBit.toNat * 2 ^ v.length + decodeX v + 1 =
                  a.xBit.toNat * 2 ^ v.length + decodeX u + cOut.toNat * (2 * 2 ^ v.length)) := by
              cases a.xBit <;> cases b.xBit <;> cases cOut <;>
                simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
            simp only [h1, h0, hfalse, ↓reduceIte, mul_zero, add_zero]
      · rcases not_and_or.mp hy with h | h <;> simp [h]

/-- Exact weight of `shiftLeftX` on equal-length quadrant words. -/
theorem shiftLeftX_series {u v : List Quadrant} (hlen : u.length = v.length) :
    (shiftLeftX (F := F)).series (u.zip v) =
      if decodeY u = decodeY v ∧ (decodeX v + 1) % 2 ^ v.length = decodeX u then 1 else 0 := by
  rw [Rep.series]
  simp only [dotProduct, shiftLeftX_tail hlen, Fintype.sum_bool]
  simp only [shiftLeftX, one_mul, Bool.toNat_false, Bool.toNat_true, zero_mul, add_zero]
  have huX := decodeX_lt u
  have hvX := decodeX_lt v
  rw [hlen] at huX
  have hmod :
      (decodeX v + 1) % 2 ^ v.length = decodeX u ↔
        decodeX v + 1 = decodeX u ∨ decodeX v + 1 = decodeX u + 2 ^ v.length := by
    by_cases hlt : decodeX v + 1 < 2 ^ v.length
    · rw [Nat.mod_eq_of_lt hlt]
      constructor
      · exact Or.inl
      · rintro (h | h) <;> omega
    · have heq : decodeX v + 1 = 2 ^ v.length := by omega
      rw [heq, Nat.mod_self]
      constructor
      · intro h; exact Or.inr (by omega)
      · rintro (h | h) <;> omega
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all

/-- **Cyclic 1-pixel horizontal shift** ([CulikKari1997]): at every resolution `k`,
`shiftLeftX` shifts the rendered image left by 1 pixel modulo `2 ^ k`. -/
theorem render_shiftLeftX (f : Series F Quadrant) (k : ℕ) (x y : Fin (2 ^ k)) :
    render ((shiftLeftX (F := F)).applySeries f) k x y =
      render f k ⟨(x.val + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ y := by
  let x' : Fin (2 ^ k) := ⟨(x.val + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  rw [render, render,
    Rep.applySeries_eq_of_unique _ _ (u₀ := pixelAddress k x' y) (by simp) fun u hu hne => by
      rw [shiftLeftX_series hu]
      have hnot : ¬ (decodeY u = decodeY (pixelAddress k x y) ∧
          (decodeX (pixelAddress k x y) + 1) % 2 ^ (pixelAddress k x y).length = decodeX u) := by
        rintro ⟨hy, hx⟩
        exact hne <| pixelAddress_eq_of_decode_eq (by simpa using hu)
          (by simpa [x'] using hx.symm) (by simpa using hy)
      simp only [hnot, ↓reduceIte]]
  rw [shiftLeftX_series (by simp)]
  simp [x']

/-- Two-state output-balanced WFT shifting an image horizontally by half a period (`x ↦ x + 1/2`
modulo `1`) by flipping the most-significant horizontal bit and copying all remaining quadrants. -/
@[expose] def shiftHalfX : Rep F (Quadrant × Quadrant) Bool where
  lam s := if s then 0 else 1
  mu ab := Matrix.of fun s s' =>
    if s' = true ∧ ((s = false ∧ ab.2 = Quadrant.flipH ab.1) ∨ (s = true ∧ ab.2 = ab.1))
    then 1 else 0
  gam _ := 1

/-- `shiftHalfX` is output-balanced, so `shiftHalfX.applyRep A` preserves
`Rep.IsAveragePreserving`. -/
theorem shiftHalfX_isOutputBalanced : (shiftHalfX (F := F)).IsOutputBalanced := by
  intro a
  ext s
  simp only [shiftHalfX, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_bool, mul_one,
    Finset.sum_apply, Bool.false_eq_true, false_and, ↓reduceIte, true_and]
  cases s with
  | false =>
    simp [Finset.sum_ite_eq']
  | true =>
    simp [Finset.sum_ite_eq']

private theorem shiftHalfX_tail_true {u v : List Quadrant} (hlen : u.length = v.length) :
    (shiftHalfX (F := F)).tail (u.zip v) true = if u = v then 1 else 0 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [Rep.tail, shiftHalfX]
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      rw [List.zip_cons_cons, Rep.tail]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool]
      rw [ih (by simpa using hlen)]
      simp only [shiftHalfX, Matrix.of_apply, Bool.false_eq_true, false_and, ↓reduceIte, zero_mul,
        true_and, Bool.true_eq_false, false_or, List.cons.injEq]
      by_cases hab : a = b <;> by_cases huv : u = v <;> simp [hab, huv, eq_comm]

private theorem shiftHalfX_series_cons (a b : Quadrant) {u v : List Quadrant}
    (hlen : u.length = v.length) :
    (shiftHalfX (F := F)).series ((a :: u).zip (b :: v)) =
      if b = Quadrant.flipH a ∧ u = v then 1 else 0 := by
  rw [Rep.series, List.zip_cons_cons, Rep.tail]
  simp only [dotProduct, Fintype.sum_bool, Matrix.mulVec, shiftHalfX_tail_true hlen]
  simp only [shiftHalfX, Matrix.of_apply, one_mul, zero_mul, add_zero, Bool.false_eq_true,
    false_and, ↓reduceIte, zero_add, true_and, or_false]
  by_cases hab : b = Quadrant.flipH a <;> by_cases huv : u = v <;> simp [hab, huv]

/-- **Cyclic half-period horizontal shift**: at every resolution `k + 1`, `shiftHalfX` shifts
the rendered image horizontally by `2 ^ k` pixels modulo `2 ^ (k + 1)` while preserving
`Rep.IsAveragePreserving`. -/
theorem render_shiftHalfX (f : Series F Quadrant) (k : ℕ) (x y : Fin (2 ^ (k + 1))) :
    render ((shiftHalfX (F := F)).applySeries f) (k + 1) x y =
      render f (k + 1)
        ⟨(x.val + 2 ^ k) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos (k + 1))⟩ y := by
  let v := pixelAddress (k + 1) x y
  have hvlen : v.length = k + 1 := length_pixelAddress (k + 1) x y
  obtain ⟨b, v', hveq⟩ := List.exists_cons_of_length_eq_add_one hvlen
  have hv'len : v'.length = k := by simpa [hvlen] using (congrArg List.length hveq).symm
  let x' : Fin (2 ^ (k + 1)) :=
    ⟨(x.val + 2 ^ k) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos (k + 1))⟩
  have huEq : Quadrant.flipH b :: v' = pixelAddress (k + 1) x' y := by
    apply pixelAddress_eq_of_decode_eq (by simp [hv'len])
    · have hbx : x.val = b.xBit.toNat * 2 ^ k + decodeX v' := by
        have := decodeX_pixelAddress (k + 1) x y
        rw [← show v = pixelAddress (k + 1) x y from rfl, hveq, decodeX_cons, hv'len] at this
        exact this.symm
      rw [decodeX_cons, Quadrant.xBit_flipH, hv'len]
      have hv'lt : decodeX v' < 2 ^ k := hv'len ▸ decodeX_lt v'
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
      cases hb : b.xBit <;>
        simp only [hb, Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true,
          zero_mul, one_mul, zero_add] at hbx ⊢
      · change 2 ^ k + decodeX v' = (x.val + 2 ^ k) % 2 ^ (k + 1)
        rw [hbx, Nat.add_comm (2 ^ k), Nat.mod_eq_of_lt (by omega)]
      · change decodeX v' = (x.val + 2 ^ k) % 2 ^ (k + 1)
        rw [hbx]
        have hsum : 2 ^ k + decodeX v' + 2 ^ k = decodeX v' + 2 ^ (k + 1) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have := decodeY_pixelAddress (k + 1) x y
      rw [← show v = pixelAddress (k + 1) x y from rfl, hveq, decodeY_cons] at this
      rw [decodeY_cons, Quadrant.yBit_flipH, this]
  rw [render, render,
    Rep.applySeries_eq_of_unique _ _ (u₀ := Quadrant.flipH b :: v') (by simp [hv'len])
      fun u hu hne => by
        obtain ⟨a, u', rfl⟩ := List.exists_cons_of_length_eq_add_one (by simpa [hvlen] using hu)
        have hu'len : u'.length = k := by simpa [hvlen] using hu
        rw [show pixelAddress (k + 1) x y = b :: v' from hveq,
          shiftHalfX_series_cons _ _ (by simp [hu'len, hv'len])]
        have hnot : ¬ (b = Quadrant.flipH a ∧ u' = v') := by
          rintro ⟨hab, rfl⟩
          exact hne (by simp [hab])
        simp only [hnot, ↓reduceIte]]
  rw [show pixelAddress (k + 1) x y = b :: v' from hveq,
    shiftHalfX_series_cons _ _ (by simp [hv'len]), huEq]
  simp [x']

end Shifts

section BiLevelSierpinski

variable {F : Type*} [CommRing F]

/-- Two-state deterministic finite automaton ([CulikKari1997]) recognizing quadtree
addresses with no `Quadrant.ne` symbol: the bi-level Sierpiński gasket. -/
@[expose] def sierpinskiDA : DA.FinAcc Bool Quadrant where
  start := true
  tr s q := s && decide (q ≠ Quadrant.ne)
  accept := {true}

instance : DecidablePred (· ∈ sierpinskiDA.accept) :=
  fun b => inferInstanceAs (Decidable (b = true))

private theorem sierpinskiDA_mtr (s : Bool) (w : List Quadrant) :
    sierpinskiDA.mtr s w = (s && w.all (fun q => decide (q ≠ Quadrant.ne))) := by
  induction w generalizing s with
  | nil => simp [FLTS.mtr]
  | cons q w ih =>
    simp only [FLTS.mtr, List.foldl_cons] at ih ⊢
    simpa [sierpinskiDA, Bool.and_assoc] using ih (s && decide (q ≠ Quadrant.ne))

private lemma binaryWord_getElem_rev {k n i : ℕ} (hn : n < 2 ^ k) (hi : i < k) :
    (binaryWord k n)[k - 1 - i]'(by rw [length_binaryWord hn]; omega) = n.testBit i := by
  have hlen := length_binaryWord hn
  have h1 : (binaryWord k n).reverse[i]'(by simp [hlen, hi]) =
      (lowBits k n)[i]'(by simp [hi]) := by
    simp [binaryWord_reverse_eq_lowBits hn]
  rw [List.getElem_reverse] at h1
  simpa [hlen, lowBits] using h1

/-- **Bi-level Sierpiński gasket rendering** ([CulikKari1997]): embedding
`sierpinskiDA` via `Rep.ofDA` assigns `1` to pixel `(x, y)` iff `x &&& y = 0` and `0` otherwise. -/
theorem render_sierpinskiDA (k : ℕ) (x y : Fin (2 ^ k)) :
    render (Rep.ofDA (F := F) sierpinskiDA).series k x y =
      if x.val &&& y.val = 0 then 1 else 0 := by
  rw [render, Rep.ofDA_series]
  have hacc : Acceptor.Accepts sierpinskiDA (pixelAddress k x y) ↔ x.val &&& y.val = 0 := by
    change sierpinskiDA.mtr true (pixelAddress k x y) = true ↔ _
    rw [sierpinskiDA_mtr, Bool.true_and, List.all_eq_true]
    have htest : ∀ i : ℕ, (hi : i < k) →
        (pixelAddress k x y)[k - 1 - i]'(by simp; omega) =
          Quadrant.ofBits (x.val.testBit i) (y.val.testBit i) := fun i hi => by
      simp [pixelAddress, binaryWord_getElem_rev x.isLt hi, binaryWord_getElem_rev y.isLt hi]
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i < k
      · have hne := hall ((pixelAddress k x y)[k - 1 - i]'(by simp; omega)) (List.getElem_mem _)
        rw [htest i hi] at hne
        cases hx : x.val.testBit i <;> cases hy : y.val.testBit i <;>
          simp [Quadrant.ofBits, hx, hy] at hne ⊢
      · have hx0 : x.val.testBit i = false :=
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hx0]
    · intro hand q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      rw [length_pixelAddress] at hj
      have hidx : k - 1 - (k - 1 - j) = j := by omega
      have hqeq : (pixelAddress k x y)[j] =
          Quadrant.ofBits (x.val.testBit (k - 1 - j)) (y.val.testBit (k - 1 - j)) := by
        simpa [hidx] using htest (k - 1 - j) (by omega)
      have hbit := congrArg (fun n => n.testBit (k - 1 - j)) hand
      rw [Nat.testBit_and, Nat.zero_testBit] at hbit
      rw [hqeq]
      cases hx : x.val.testBit (k - 1 - j) <;> cases hy : y.val.testBit (k - 1 - j) <;>
        simp [Quadrant.ofBits, hx, hy] at hbit ⊢
  by_cases h : x.val &&& y.val = 0
  · simp [h, hacc.mpr h]
  · simp [h, mt hacc.mp h]

end BiLevelSierpinski

/-! ### Non-vacuity, boundary, and III.4 fit witnesses -/

/-- Non-average-preserving WFA witness: the constant-1 transition with zero off-diagonal weights
on `sw` only fails `IsAveragePreserving` (`1 ≠ 4`). -/
private example : ¬ (⟨fun _ => (1 : ℚ),
    fun q => Matrix.of fun (_ _ : Unit) => if q = Quadrant.sw then 1 else 0,
    fun _ => 1⟩ : Rep ℚ Quadrant Unit).IsAveragePreserving := by
  intro h
  have h0 := congrFun h ()
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Quadrant.card_quadrant, Fintype.sum_unique, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h0
  norm_num at h0

/-- Unreachable-state separation: a WFA can realize an average-preserving series (`0`) without
itself satisfying `Rep.IsAveragePreserving` (because an unreachable state violates the eigenvector
condition). -/
private example :
    let r : Rep ℚ Quadrant Bool :=
      ⟨fun b => if b then 0 else 1,
       fun _ => Matrix.of fun b b' => if b = false ∧ b' = false then 1 else 0,
       fun b => if b then 1 else 0⟩
    r.series.IsAveragePreserving ∧ ¬ r.IsAveragePreserving := by
  intro r
  constructor
  · have hzero : ∀ w, r.series w = 0 := fun w => by
      have ht : ∀ w, r.tail w false = 0 := fun w => by
        induction w with
        | nil => rfl
        | cons _ w ih =>
          rw [Rep.tail]
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, ih]
          simp [r]
      rw [Rep.series]
      simp only [dotProduct, Fintype.sum_bool, ht]
      simp [r]
    intro w
    simp [hzero]
  · intro h
    have h1 := congrFun h true
    simp only [r, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Quadrant.card_quadrant, Bool.true_eq_false, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, mul_one] at h1
    norm_num at h1

/-- Fit with III.4 / `Cslib.WangTile.Rectangle`: any `2 ^ k × 2 ^ k` Wang-tile rectangle projected
to scalar intensities `π : WangTile → ℚ` is realized at resolution `k` by the average-preserving
WFA `repOfGrid`. -/
private example {τ : List WangTile} {k : ℕ} (R : WangTile.Rectangle τ (2 ^ k) (2 ^ k))
    (π : WangTile → ℚ) :
    (repOfGrid k (fun x y => π (R.tile x y))).IsAveragePreserving ∧
      ∀ x y, render (repOfGrid k (fun x y => π (R.tile x y))).series k x y = π (R.tile x y) :=
  ⟨repOfGrid_isAveragePreserving k _,
    fun x y => congrFun (congrFun (render_repOfGrid_self k _) x) y⟩

/-- Applying the output-balanced `shiftHalfX` WFT to the average-preserving `rampX` WFA yields
an average-preserving WFA realizing the half-shifted gradient. -/
private example :
    ((shiftHalfX (F := ℚ)).applyRep (rampX (K := ℚ))).IsAveragePreserving :=
  rampX_isAveragePreserving.applyRep rfl shiftHalfX_isOutputBalanced

end ExamplesAndTransformations

end Cslib.Automata.Weighted.DigitalImage
