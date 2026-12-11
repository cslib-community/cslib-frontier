/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Data.Finset.Card

/-!
# Edge gadget for NP-hardness of deterministic communication complexity

A `6 × 5` Boolean edge gadget with four internal core rows (`0..3`) and two endpoint rows
`u` (`4`) and `v` (`5`).

```
      c0 c1 c2 c3 c4
e0 =   1  1  1  1  1
e1 =   0  0  0  1  1
e2 =   0  0  1  0  1
e3 =   0  1  0  0  0
u  =   1  1  1  0  0
v  =   1  1  0  1  0
```

Its four key properties are:

1. Covering the `1`-entries of the four core rows alone requires at least `4` monochromatic
   `1`-rectangles (`four_le_card_of_cover_edgeCore`), witnessed by a `4`-element fooling set.
2. Covering the `1`-entries of all six rows requires at least `5` monochromatic `1`-rectangles
   (`five_le_card_of_cover_edgeFull`).
3. Removing endpoint row `v` (while allowing arbitrary all-zero background rows) leaves a matrix
   computed by an explicit deterministic protocol of depth `3` (`edgeProtocolU`).
4. Removing endpoint row `u` (while allowing arbitrary all-zero background rows) leaves a matrix
   computed by an explicit deterministic protocol of depth `3` (`edgeProtocolV`).

## Main definitions

* `Cslib.Complexity.MinCC.edgeCoreEntry`: the `4 × 5` internal core block of an edge gadget.
* `Cslib.Complexity.MinCC.edgeUEntry`, `Cslib.Complexity.MinCC.edgeVEntry`: the `5`-bit patterns
  of the two endpoint rows.
* `Cslib.Complexity.MinCC.edgeFullEntry`: the combined `6 × 5` edge gadget.
* `Cslib.Complexity.MinCC.edgeProtocolU`, `Cslib.Complexity.MinCC.edgeProtocolV`: explicit
  depth-`3` protocols when one endpoint row is absent.

## Main results

* `Cslib.Complexity.MinCC.four_le_card_of_cover_edgeCore`: the core requires at least `4`
  monochromatic `1`-rectangles.
* `Cslib.Complexity.MinCC.five_le_card_of_cover_edgeFull`: the full `6 × 5` gadget requires at
  least `5` monochromatic `1`-rectangles.
* `Cslib.Complexity.MinCC.depth_edgeProtocolU`, `Cslib.Complexity.MinCC.depth_edgeProtocolV`,
  `Cslib.Complexity.MinCC.run_edgeProtocolU`, `Cslib.Complexity.MinCC.run_edgeProtocolV`:
  depth and correctness of the two depth-`3` protocols.
-/

public section

namespace Cslib.Complexity.MinCC

open Cslib.Communication

/-! ### The `6 × 5` edge gadget matrix -/

/-- The `4 × 5` core block of the edge gadget. -/
@[expose] def edgeCoreEntry (r : Fin 4) (c : Fin 5) : Bool :=
  match r.val, c.val with
  | 0, _ => true
  | 1, 3 | 1, 4 => true
  | 2, 2 | 2, 4 => true
  | 3, 1 => true
  | _, _ => false

/-- The `5`-bit row pattern of the first endpoint `u` of an edge: `11100`. -/
@[expose] def edgeUEntry (c : Fin 5) : Bool :=
  decide (c.val < 3)

/-- The `5`-bit row pattern of the second endpoint `v` of an edge: `11010`. -/
@[expose] def edgeVEntry (c : Fin 5) : Bool :=
  decide (c.val = 0 ∨ c.val = 1 ∨ c.val = 3)

/-- The full `6 × 5` edge gadget: rows `0..3` are the core, row `4` is `u`, row `5` is `v`. -/
@[expose] def edgeFullEntry (r : Fin 6) (c : Fin 5) : Bool :=
  if h : r.val < 4 then edgeCoreEntry ⟨r.val, h⟩ c
  else if r.val = 4 then edgeUEntry c
  else edgeVEntry c

/-! ### Rectangle lower bounds -/

/-- **Core lower bound.** Any family of monochromatic `1`-rectangles covering the `1`-entries of
an embedded `4 × 5` core has size at least `4`. -/
theorem four_le_card_of_cover_edgeCore
    {X Y ι : Type*} {f : X → Y → Bool}
    {rx : Fin 4 → X} {cy : Fin 5 → Y}
    (hmatch : ∀ i j, f (rx i) (cy j) = edgeCoreEntry i j)
    {S : Finset ι} {A : ι → Set X} {B : ι → Set Y}
    (hmono : ∀ t ∈ S, ∀ x ∈ A t, ∀ y ∈ B t, f x y = true)
    (hcov : ∀ i j, edgeCoreEntry i j = true → ∃ t ∈ S, rx i ∈ A t ∧ cy j ∈ B t) :
    4 ≤ S.card := by
  classical
  obtain ⟨t0, ht0S, hx0, hy0⟩ := hcov 0 0 rfl
  obtain ⟨t1, ht1S, hx1, hy1⟩ := hcov 1 3 rfl
  obtain ⟨t2, ht2S, hx2, hy2⟩ := hcov 2 2 rfl
  obtain ⟨t3, ht3S, hx3, hy3⟩ := hcov 3 1 rfl
  have hne : ∀ {t : ι} {i : Fin 4} {j : Fin 5},
      t ∈ S → rx i ∈ A t → cy j ∈ B t → edgeCoreEntry i j = false → False := by
    intro t i j ht hxi hyj hfalse
    have h1 := hmono t ht (rx i) hxi (cy j) hyj
    rw [hmatch i j, hfalse] at h1
    exact Bool.false_ne_true h1
  have h01 : t0 ≠ t1 := fun h => hne ht0S (h ▸ hx1) hy0 rfl
  have h02 : t0 ≠ t2 := fun h => hne ht0S (h ▸ hx2) hy0 rfl
  have h03 : t0 ≠ t3 := fun h => hne ht0S (h ▸ hx3) hy0 rfl
  have h12 : t1 ≠ t2 := fun h => hne ht1S hx1 (h ▸ hy2) rfl
  have h13 : t1 ≠ t3 := fun h => hne ht1S hx1 (h ▸ hy3) rfl
  have h23 : t2 ≠ t3 := fun h => hne ht2S hx2 (h ▸ hy3) rfl
  have hsub : ({t0, t1, t2, t3} : Finset ι) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({t0, t1, t2, t3} : Finset ι).card = 4 := by
    simp [h01, h02, h03, h12, h13, h23]
  exact hcard ▸ Finset.card_le_card hsub

/-- **Full edge gadget lower bound.** Any family of monochromatic `1`-rectangles covering the
`1`-entries of an embedded `6 × 5` edge gadget has size at least `5`. -/
theorem five_le_card_of_cover_edgeFull
    {X Y ι : Type*} {f : X → Y → Bool}
    {rx : Fin 6 → X} {cy : Fin 5 → Y}
    (hmatch : ∀ i j, f (rx i) (cy j) = edgeFullEntry i j)
    {S : Finset ι} {A : ι → Set X} {B : ι → Set Y}
    (hmono : ∀ t ∈ S, ∀ x ∈ A t, ∀ y ∈ B t, f x y = true)
    (hcov : ∀ i j, edgeFullEntry i j = true → ∃ t ∈ S, rx i ∈ A t ∧ cy j ∈ B t) :
    5 ≤ S.card := by
  classical
  by_contra hlt
  have hle : S.card ≤ 4 := Nat.le_of_not_lt hlt
  obtain ⟨t1, ht1S, hx1, hy1⟩ := hcov 1 3 rfl
  obtain ⟨t2, ht2S, hx2, hy2⟩ := hcov 2 2 rfl
  obtain ⟨t3, ht3S, hx3, hy3⟩ := hcov 3 1 rfl
  obtain ⟨t4, ht4S, hx4, hy4⟩ := hcov 4 0 rfl
  have hne : ∀ {t : ι} {i : Fin 6} {j : Fin 5},
      t ∈ S → rx i ∈ A t → cy j ∈ B t → edgeFullEntry i j = false → False := by
    intro t i j ht hxi hyj hfalse
    have h1 := hmono t ht (rx i) hxi (cy j) hyj
    rw [hmatch i j, hfalse] at h1
    exact Bool.false_ne_true h1
  have h12 : t1 ≠ t2 := fun h => hne ht1S hx1 (h ▸ hy2) rfl
  have h13 : t1 ≠ t3 := fun h => hne ht1S hx1 (h ▸ hy3) rfl
  have h14 : t1 ≠ t4 := fun h => hne ht1S (h ▸ hx4) hy1 rfl
  have h23 : t2 ≠ t3 := fun h => hne ht2S hx2 (h ▸ hy3) rfl
  have h24 : t2 ≠ t4 := fun h => hne ht4S (h ▸ hx2) hy4 rfl
  have h34 : t3 ≠ t4 := fun h => hne ht4S (h ▸ hx3) hy4 rfl
  have hsub : ({t1, t2, t3, t4} : Finset ι) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({t1, t2, t3, t4} : Finset ι).card = 4 := by
    simp [h12, h13, h14, h23, h24, h34]
  have hSeq : S = {t1, t2, t3, t4} :=
    (Finset.eq_of_subset_of_card_le hsub (hcard ▸ hle)).symm
  have hmem : ∀ {t : ι}, t ∈ S → t = t1 ∨ t = t2 ∨ t = t3 ∨ t = t4 := by
    intro t ht
    rw [hSeq] at ht
    simpa [Finset.mem_insert, Finset.mem_singleton] using ht
  -- `(v, c0) = (5, 0)` must lie in `t4`.
  obtain ⟨tv0, htv0S, hxv0, hyv0⟩ := hcov 5 0 rfl
  have hx5t4 : rx 5 ∈ A t4 := by
    rcases hmem htv0S with rfl | rfl | rfl | rfl
    · exact (hne ht1S hx1 hyv0 rfl).elim
    · exact (hne ht2S hx2 hyv0 rfl).elim
    · exact (hne ht3S hx3 hyv0 rfl).elim
    · exact hxv0
  -- `(u, c2) = (4, 2)` must lie in `t2`.
  obtain ⟨tu2, htu2S, hxu2, hyu2⟩ := hcov 4 2 rfl
  have hx4t2 : rx 4 ∈ A t2 := by
    rcases hmem htu2S with rfl | rfl | rfl | rfl
    · exact (hne ht1S hxu2 hy1 rfl).elim
    · exact hxu2
    · exact (hne ht3S hx3 hyu2 rfl).elim
    · exact (hne ht4S hx5t4 hyu2 rfl).elim
  -- `(v, c3) = (5, 3)` must lie in `t1`.
  obtain ⟨tv3, htv3S, hxv3, hyv3⟩ := hcov 5 3 rfl
  have hx5t1 : rx 5 ∈ A t1 := by
    rcases hmem htv3S with rfl | rfl | rfl | rfl
    · exact hxv3
    · exact (hne ht2S hxv3 hy2 rfl).elim
    · exact (hne ht3S hx3 hyv3 rfl).elim
    · exact (hne ht4S hx4 hyv3 rfl).elim
  -- Now `(e0, c4) = (0, 4)` cannot lie in any of `t1, t2, t3, t4`.
  obtain ⟨te04, hte04S, _, hye04⟩ := hcov 0 4 rfl
  rcases hmem hte04S with rfl | rfl | rfl | rfl
  · exact hne ht1S hx5t1 hye04 rfl
  · exact hne ht2S hx4t2 hye04 rfl
  · exact hne ht3S hx3 hye04 rfl
  · exact hne ht4S hx4 hye04 rfl

/-! ### Depth-3 protocols when one endpoint is removed -/

/-- Explicit depth-`3` protocol for an edge block when endpoint `v` has been removed (leaving the
four core rows, possibly endpoint `u`, and arbitrary all-zero background rows). -/
@[expose] def edgeProtocolU {X Y : Type*}
    (isE0 isE1 isE2 isE3 isU : X → Bool) (colIdx : Y → Fin 5) : Protocol X Y Bool :=
  .alice (fun x => isE2 x || isE3 x)
    (.bob (fun y => decide ((colIdx y).val = 3 ∨ (colIdx y).val = 4))
      (.alice (fun x => isE0 x || isU x) (.output false) (.output true))
      (.alice (fun x => isE0 x || isE1 x) (.output false) (.output true)))
    (.alice isE3
      (.bob (fun y => decide ((colIdx y).val = 2 ∨ (colIdx y).val = 4))
        (.output false) (.output true))
      (.bob (fun y => decide ((colIdx y).val = 1)) (.output false) (.output true)))

/-- Explicit depth-`3` protocol for an edge block when endpoint `u` has been removed (leaving the
four core rows, possibly endpoint `v`, and arbitrary all-zero background rows). -/
@[expose] def edgeProtocolV {X Y : Type*}
    (isE0 isE1 isE2 isE3 isV : X → Bool) (colIdx : Y → Fin 5) : Protocol X Y Bool :=
  .alice (fun x => isE1 x || isE3 x)
    (.bob (fun y => decide ((colIdx y).val = 2 ∨ (colIdx y).val = 4))
      (.alice (fun x => isE0 x || isV x) (.output false) (.output true))
      (.alice (fun x => isE0 x || isE2 x) (.output false) (.output true)))
    (.alice isE3
      (.bob (fun y => decide ((colIdx y).val = 3 ∨ (colIdx y).val = 4))
        (.output false) (.output true))
      (.bob (fun y => decide ((colIdx y).val = 1)) (.output false) (.output true)))

/-- `edgeProtocolU` has depth `3`. -/
@[simp] theorem depth_edgeProtocolU {X Y : Type*}
    (isE0 isE1 isE2 isE3 isU : X → Bool) (colIdx : Y → Fin 5) :
    (edgeProtocolU isE0 isE1 isE2 isE3 isU colIdx).depth = 3 :=
  rfl

/-- `edgeProtocolV` has depth `3`. -/
@[simp] theorem depth_edgeProtocolV {X Y : Type*}
    (isE0 isE1 isE2 isE3 isV : X → Bool) (colIdx : Y → Fin 5) :
    (edgeProtocolV isE0 isE1 isE2 isE3 isV colIdx).depth = 3 :=
  rfl

/-- Correctness of `edgeProtocolU` on disjoint indicators `isE0..isE3, isU`. -/
theorem run_edgeProtocolU {X Y : Type*}
    {isE0 isE1 isE2 isE3 isU : X → Bool} {colIdx : Y → Fin 5} {x : X} {y : Y}
    (hdisj :
      (isE0 x = true → isE1 x = false ∧ isE2 x = false ∧ isE3 x = false ∧ isU x = false) ∧
      (isE1 x = true → isE0 x = false ∧ isE2 x = false ∧ isE3 x = false ∧ isU x = false) ∧
      (isE2 x = true → isE0 x = false ∧ isE1 x = false ∧ isE3 x = false ∧ isU x = false) ∧
      (isE3 x = true → isE0 x = false ∧ isE1 x = false ∧ isE2 x = false ∧ isU x = false) ∧
      (isU x = true → isE0 x = false ∧ isE1 x = false ∧ isE2 x = false ∧ isE3 x = false)) :
    (edgeProtocolU isE0 isE1 isE2 isE3 isU colIdx).run x y =
      if isE0 x then edgeCoreEntry 0 (colIdx y)
      else if isE1 x then edgeCoreEntry 1 (colIdx y)
      else if isE2 x then edgeCoreEntry 2 (colIdx y)
      else if isE3 x then edgeCoreEntry 3 (colIdx y)
      else if isU x then edgeUEntry (colIdx y)
      else false := by
  rcases hdisj with ⟨h0, h1, h2, h3, hu⟩
  cases he0 : isE0 x <;> cases he1 : isE1 x <;> cases he2 : isE2 x <;>
    cases he3 : isE3 x <;> cases heu : isU x <;>
    simp only [he0, he1, he2, he3, heu, true_implies, Bool.true_eq_false, false_and,
      and_false] at h0 h1 h2 h3 hu
  all_goals
    rcases h : colIdx y with ⟨_ | _ | _ | _ | _ | c, hc⟩
    · simp [edgeProtocolU, edgeCoreEntry, edgeUEntry, he0, he1, he2, he3, heu, h]
    · simp [edgeProtocolU, edgeCoreEntry, edgeUEntry, he0, he1, he2, he3, heu, h]
    · simp [edgeProtocolU, edgeCoreEntry, edgeUEntry, he0, he1, he2, he3, heu, h]
    · simp [edgeProtocolU, edgeCoreEntry, edgeUEntry, he0, he1, he2, he3, heu, h]
    · simp [edgeProtocolU, edgeCoreEntry, edgeUEntry, he0, he1, he2, he3, heu, h]
    · omega

/-- Correctness of `edgeProtocolV` on disjoint indicators `isE0..isE3, isV`. -/
theorem run_edgeProtocolV {X Y : Type*}
    {isE0 isE1 isE2 isE3 isV : X → Bool} {colIdx : Y → Fin 5} {x : X} {y : Y}
    (hdisj :
      (isE0 x = true → isE1 x = false ∧ isE2 x = false ∧ isE3 x = false ∧ isV x = false) ∧
      (isE1 x = true → isE0 x = false ∧ isE2 x = false ∧ isE3 x = false ∧ isV x = false) ∧
      (isE2 x = true → isE0 x = false ∧ isE1 x = false ∧ isE3 x = false ∧ isV x = false) ∧
      (isE3 x = true → isE0 x = false ∧ isE1 x = false ∧ isE2 x = false ∧ isV x = false) ∧
      (isV x = true → isE0 x = false ∧ isE1 x = false ∧ isE2 x = false ∧ isE3 x = false)) :
    (edgeProtocolV isE0 isE1 isE2 isE3 isV colIdx).run x y =
      if isE0 x then edgeCoreEntry 0 (colIdx y)
      else if isE1 x then edgeCoreEntry 1 (colIdx y)
      else if isE2 x then edgeCoreEntry 2 (colIdx y)
      else if isE3 x then edgeCoreEntry 3 (colIdx y)
      else if isV x then edgeVEntry (colIdx y)
      else false := by
  rcases hdisj with ⟨h0, h1, h2, h3, hv⟩
  cases he0 : isE0 x <;> cases he1 : isE1 x <;> cases he2 : isE2 x <;>
    cases he3 : isE3 x <;> cases hev : isV x <;>
    simp only [he0, he1, he2, he3, hev, true_implies, Bool.true_eq_false, false_and,
      and_false] at h0 h1 h2 h3 hv
  all_goals
    rcases h : colIdx y with ⟨_ | _ | _ | _ | _ | c, hc⟩
    · simp [edgeProtocolV, edgeCoreEntry, edgeVEntry, he0, he1, he2, he3, hev, h]
    · simp [edgeProtocolV, edgeCoreEntry, edgeVEntry, he0, he1, he2, he3, hev, h]
    · simp [edgeProtocolV, edgeCoreEntry, edgeVEntry, he0, he1, he2, he3, hev, h]
    · simp [edgeProtocolV, edgeCoreEntry, edgeVEntry, he0, he1, he2, he3, hev, h]
    · simp [edgeProtocolV, edgeCoreEntry, edgeVEntry, he0, he1, he2, he3, hev, h]
    · omega

end Cslib.Complexity.MinCC
