/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Deque.Lifetime
public import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalLift
public import CslibFrontier.DataStructure.SplayTree.Deque.DateColumns
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid

/-!
# Lifted physical grids, previous-date agreement, and visibility records

This module lifts any sequence of physical touch sets `X : Fin rs.length → Finset (Fin n)`
through a synchronized signed `Labeled` trace (`Physical.Lift`), proves exact equality of
previous-contact dates on surviving core columns (`height_core`, `height_nonraw`), and transfers
physical weak and strict previous-date records to the lifted split-column grid (`weakRecord`,
`strictRecord`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Deque.Physical.Lift`: synchronized physical execution and
  signed `Labeled` trace.
* `Cslib.DataStructure.SplayTree.Deque.Physical.Lift.label`,
  `Lift.column`, `Lift.marks`, `Lift.grid`: lifted column mapping and positive-row grid.
* `Cslib.DataStructure.SplayTree.Deque.Physical.Lift.time`,
  `Lift.physicalGrid`: 1-indexed timestamp and unlifted physical touch grid.

## Main results

* `Cslib.DataStructure.SplayTree.Deque.Physical.Lift.grid_card`: exact point-count preservation
  between the physical and lifted grids.
* `Cslib.DataStructure.SplayTree.Deque.Physical.Lift.label_endpoint`,
  `Lift.label_before`: endpoint and pre-operation key correspondence for `Lift.label`.
* `Cslib.DataStructure.SplayTree.Deque.Physical.Lift.height_core`,
  `Lift.height_nonraw`: exact equality of `colHeightBelow` between the lifted and physical grids
  on surviving core and non-request columns.
* `Cslib.DataStructure.SplayTree.Deque.Physical.Lift.weakRecord`,
  `Lift.strictRecord`: weak and strict previous-date records on the lifted grid from physical
  ray dominance.
-/

public section

namespace Cslib.DataStructure.SplayTree.Deque.Physical

open Cslib.DataStructure.SplayTree.Geometry

variable {n : ℕ}

/-- Witness pairing a physical deque trace with a synchronized signed `Labeled` trace. -/
structure Lift (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n))) (u : Finset ℤ)
    (rs : List LifetimeRow) : Prop where
  /-- Valid signed lifetime trace. -/
  labeled : Labeled u rs
  /-- Order-isomorphic synchronization with the physical execution. -/
  same : Synchronized s ops u (rs.map LifetimeRow.cmd)

namespace Lift

section Grid

variable {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))} {u : Finset ℤ}
variable {rs : List LifetimeRow} (L : Lift s ops u rs)

include L in
/-- Operation list and signed trace have equal lengths. -/
theorem length_eq : ops.length = rs.length := by
  simpa using L.same.length_eq

/-- Physical operation at row `i`. -/
@[expose] def atOp (i : Fin rs.length) : KeyedOp (Fin n) :=
  ops[i.val]'(L.length_eq.symm ▸ i.isLt)

/-- Physical keys active during operation `i`. -/
@[expose] def activeKeys (i : Fin rs.length) : Finset (Fin n) :=
  (L.atOp i).live (before s ops i)

include L in
/-- The active live set computed for row `i`'s command from
`before u (rs.map LifetimeRow.cmd) i` equals the recorded `rs[i].live`. -/
theorem targetLive (i : Fin rs.length) :
    ((rs.map LifetimeRow.cmd)[i.val]'(by simp)).live
      (before u (rs.map LifetimeRow.cmd) i) = rs[i].live := by
  rw [before_of_labeled L.labeled i i.isLt, List.getElem_map]
  rfl

/-- Order isomorphism sending active physical keys at row `i` to signed lifetime labels. -/
@[expose] noncomputable def label (i : Fin rs.length) : L.activeKeys i ≃o rs[i].live :=
  (L.same.rowEquiv i (L.length_eq.symm ▸ i.isLt)).trans
    (Set.orderIsoOfEq _ _ (congrArg (fun F : Finset ℤ => (F : Set ℤ)) (L.targetLive i)))

/-- `L.label i` maps the active physical endpoint `(L.atOp i).key` to `rs[i].key`. -/
theorem label_endpoint (i : Fin rs.length) :
    (L.label i ⟨(L.atOp i).key, Finset.mem_insert_self ..⟩).val = rs[i].key :=
  (L.same.endpoint i (L.length_eq.symm ▸ i.isLt)).trans (by simp [LifetimeRow.cmd])

/-- Split-column index in `Fin rs.length` assigned to active physical key `x` at row `i`. -/
@[expose] noncomputable def column (i : Fin rs.length) (x : L.activeKeys i) : Fin rs.length :=
  (L.labeled.rowEncoding i).column (L.label i x).val

private theorem column_injective (i : Fin rs.length) : Function.Injective (L.column i) := by
  intro x y he
  apply (L.label i).injective
  exact Subtype.ext
    ((L.labeled.rowEncoding i).key_injective (L.label i x).property (L.label i y).property he)

/-- `L.column i` sends the physical endpoint of row `i` to `L.labeled.request i`. -/
theorem column_endpoint (i : Fin rs.length) :
    L.column i ⟨(L.atOp i).key, Finset.mem_insert_self ..⟩ = L.labeled.request i := by
  simp only [column, L.label_endpoint, DateColumns.RowEncoding.column_endpoint,
    Labeled.rowEncoding_request]

/-- Image of a physical touch set `X ⊆ L.activeKeys i` in split lifetime columns. -/
@[expose] noncomputable def marks (i : Fin rs.length) (X : Finset (Fin n))
    (hX : X ⊆ L.activeKeys i) : Finset (Fin rs.length) :=
  X.attach.image fun x => L.column i ⟨x.val, hX x.property⟩

private theorem mem_marks (i : Fin rs.length) {X : Finset (Fin n)} {hX : X ⊆ L.activeKeys i}
    {y : Fin rs.length} :
    y ∈ L.marks i X hX ↔ ∃ x : X, L.column i ⟨x.val, hX x.property⟩ = y := by
  simp [marks]

@[simp] private theorem marks_card (i : Fin rs.length) (X : Finset (Fin n))
    (hX : X ⊆ L.activeKeys i) : (L.marks i X hX).card = X.card := by
  unfold marks
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro a b h
  have he := L.column_injective i h
  exact Subtype.ext (congrArg (fun z : L.activeKeys i => z.val) he)

/-- Lifted 2D history produced by mapping each physical touch set `X i` to split columns. -/
@[expose] noncomputable def grid (X : Fin rs.length → Finset (Fin n))
    (hX : ∀ i, X i ⊆ L.activeKeys i) : History rs.length :=
  historyFromTrace ∅ 1 (List.ofFn fun i => L.marks i (X i) (hX i))

/-- Membership characterization for `L.grid X hX`. -/
theorem mem_grid {X : Fin rs.length → Finset (Fin n)} {hX : ∀ i, X i ⊆ L.activeKeys i}
    {p : Point rs.length} :
    p ∈ L.grid X hX ↔ ∃ (i : Fin rs.length) (x : X i),
      p.1 = L.column i ⟨x.val, hX i x.property⟩ ∧ p.2 = (i.val : ℤ) + 1 := by
  rw [grid, mem_historyFromTrace]
  simp only [Finset.notMem_empty, false_or, List.length_ofFn, List.getElem_ofFn, L.mem_marks,
    Int.natCast_add, Int.natCast_one]
  constructor
  · rintro ⟨i, hi, ⟨x, h⟩, hh⟩
    exact ⟨⟨i, hi⟩, x, h.symm, by simpa [add_comm] using hh⟩
  · rintro ⟨i, x, h, hh⟩
    exact ⟨i, i.isLt, ⟨x, h.symm⟩, by omega⟩

/-- Exact cardinality preservation between the lifted grid and physical touch sets. -/
theorem grid_card (X : Fin rs.length → Finset (Fin n)) (hX : ∀ i, X i ⊆ L.activeKeys i) :
    (L.grid X hX).card = (List.ofFn fun i => (X i).card).sum := by
  rw [grid, card_historyFromTrace (historyBelow_empty rs.length 1), Finset.card_empty, zero_add,
    traceCost, List.map_ofFn]
  simp [Function.comp_def]

end Grid

/-! ### Core-column date correspondence and lifted records -/

section Dates

variable {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))} {u : Finset ℤ}
variable {rs : List LifetimeRow} (L : Lift s ops u rs)

/-- 1-indexed integer timestamp of row `i`. -/
@[expose] def time (i : Fin rs.length) : ℤ :=
  (i.val : ℤ) + 1

private theorem core_of_fits {i j : Fin rs.length} (hij : i < j) (x : L.activeKeys i)
    (hf : Fits (L.label i x).val (rs.length - j.val)) :
    L.labeled.dateColumns.address (L.column i x) = coreAddress rs (L.label i x).val := by
  have hfit := hf.mono (show rs.length - j.val ≤ rs.length - (i.val + 1) by omega)
  have hnext := ((L.labeled.atRow i i.isLt).next (L.label i x).property).resolve_right
    (not_not_intro hfit)
  apply (L.labeled.rowEncoding i).address_of_survivor (L.label i x).property
  cases hp : rs[i].op.isPush with
  | true => exact .inr rfl
  | false =>
    change rs[i.val].op.isPush = false at hp
    exact .inl (Finset.mem_erase.mp (show (L.label i x).val ∈ rs[i].before.erase rs[i].key by
      simpa [LifetimeRow.after, LifetimeRow.cmd, KeyedOp.next, hp] using hnext)).1

private theorem physical_of_fits {i j : Fin rs.length} (hij : i < j) (x : L.activeKeys i)
    (hf : Fits (L.label i x).val (rs.length - j.val)) :
    ∃ y : before s ops j, y.val = x.val ∧ (L.same.stateEquiv j y).val = (L.label i x).val := by
  let o := L.same.rowEquiv i (L.length_eq.symm ▸ i.isLt)
  let lj := (L.label i x).val
  have surv : Survives u (rs.map LifetimeRow.cmd) lj (time i) j := by
    refine ⟨by unfold time; exact_mod_cast Nat.add_lt_add_right hij 1, ?_⟩
    intro k hkj hlo
    rw [before_of_labeled L.labeled k (lt_of_le_of_lt hkj j.isLt)]
    apply L.labeled.before_of_live i k (by unfold time at hlo; omega) (by omega)
      (L.label i x).property
    exact hf.mono (by omega)
  have hj' : j.val < (rs.map LifetimeRow.cmd).length := by simp
  let w := L.same.stateEquiv j
  let v : before u (rs.map LifetimeRow.cmd) j := ⟨lj, surv.2 j le_rfl surv.1⟩
  let y := w.symm v
  refine ⟨y, ?_, congrArg Subtype.val (w.apply_symm_apply v)⟩
  have hcont := L.same.symm.row_to_upper (x := lj) hij hj' le_rfl surv (o x).property
  have er : L.same.symm.rowEquiv i (by simp) = o.symm := Subsingleton.elim _ _
  have es : L.same.symm.stateEquiv j = w.symm := Subsingleton.elim _ _
  rw [er, es] at hcont
  let x' : (ops[i.val]'(L.length_eq.symm ▸ i.isLt)).live (before s ops i.val) := x
  have hcont' : (o.symm (o x')).val = y.val := hcont
  exact hcont'.symm.trans (congrArg Subtype.val (o.symm_apply_apply x'))

private theorem column_decode (i : Fin rs.length) (x : L.activeKeys i) :
    L.labeled.dateColumns.address (L.column i x) / 2 = (L.label i x).val :=
  (L.labeled.rowEncoding i).decode (L.label i x).property

/-- Physical positive-row touch history formed by `X`. -/
@[expose] noncomputable def physicalGrid (X : Fin rs.length → Finset (Fin n)) : History n :=
  historyFromTrace ∅ 1 (List.ofFn X)

/-- Membership characterization for `physicalGrid X`. -/
theorem mem_physicalGrid (X : Fin rs.length → Finset (Fin n)) (p : Point n) :
    p ∈ physicalGrid X ↔ ∃ i, p.1 ∈ X i ∧ p.2 = time i := by
  rw [physicalGrid, mem_historyFromTrace]
  simp only [Finset.notMem_empty, false_or, List.length_ofFn, List.getElem_ofFn,
    Int.natCast_add, Int.natCast_one]
  constructor
  · rintro ⟨k, hk, hx, ht⟩
    exact ⟨⟨k, hk⟩, hx, by simpa [time, add_comm] using ht⟩
  · rintro ⟨i, hx, ht⟩
    exact ⟨i, i.isLt, hx, by simpa [time, add_comm] using ht⟩

variable {X : Fin rs.length → Finset (Fin n)} (hX : ∀ i, X i ⊆ L.activeKeys i)
variable (hraw : ∀ i, (L.atOp i).key ∈ X i)

private theorem point_of_fits {z : Fin rs.length} {t : ℤ} {j : Fin rs.length} (ht : t < time j)
    (hmem : (z, t) ∈ L.grid X hX)
    (hf : Fits (L.labeled.dateColumns.address z / 2) (rs.length - j.val)) :
    ∃ y : before s ops j, (y.val, t) ∈ physicalGrid X ∧
      L.labeled.dateColumns.address z = coreAddress rs (L.same.stateEquiv j y).val := by
  obtain ⟨i, x, he, htx⟩ := L.mem_grid.mp hmem
  change z = _ at he
  change t = time i at htx
  subst z t
  let v : L.activeKeys i := ⟨x.val, hX i x.property⟩
  have hij : i < j := by unfold time at ht; exact_mod_cast (by omega : i.val < j.val)
  rw [L.column_decode] at hf
  obtain ⟨y, hy, hk⟩ := L.physical_of_fits hij v hf
  refine ⟨y, (mem_physicalGrid X _).mpr ⟨i, hy ▸ x.property, rfl⟩, ?_⟩
  rw [hk]
  exact L.core_of_fits hij v hf

include hraw in
/-- On every surviving physical key `y` at step `j`, the previous contact date in the lifted
split-column grid equals the physical previous contact date. -/
theorem height_core (j : Fin rs.length) (y : before s ops j) {z : Fin rs.length}
    (hz : L.labeled.dateColumns.address z = coreAddress rs (L.same.stateEquiv j y).val) :
    colHeightBelow (L.grid X hX) z (time j) = colHeightBelow (physicalGrid X) y.val (time j) := by
  let key := (L.same.stateEquiv j y).val
  have hyf : Fits key (rs.length - j.val) := by
    apply L.labeled.fitsAt j j.isLt
    apply Finset.mem_insert_of_mem
    rw [← before_of_labeled L.labeled j j.isLt]
    exact (L.same.stateEquiv j y).property
  have hf : Fits (L.labeled.dateColumns.address z / 2) (rs.length - j.val) := by
    rw [hz]
    exact (L.labeled.dateColumns.core_key key) ▸ hyf
  apply le_antisymm
  · by_cases hp : 0 < colHeightBelow (L.grid X hX) z (time j)
    · obtain ⟨hm, ht⟩ := colHeightBelow_mem_of_pos hp
      obtain ⟨w, hw, ha⟩ := L.point_of_fits hX ht hm hf
      have he : w = y := (L.same.stateEquiv j).injective (Subtype.ext
        ((core_strictMono rs).injective (ha.symm.trans hz)))
      exact le_colHeightBelow_of_mem (he ▸ hw) ht
    · exact (le_of_not_gt hp).trans (colHeightBelow_nonneg ..)
  · by_cases hp : 0 < colHeightBelow (physicalGrid X) y.val (time j)
    · set d := colHeightBelow (physicalGrid X) y.val (time j) with hd
      obtain ⟨hm, ht⟩ := colHeightBelow_mem_of_pos hp
      obtain ⟨i, hxi, htx⟩ := (mem_physicalGrid X _).mp hm
      change d = time i at htx
      have hi : i < j := by
        change d < time j at ht
        rw [htx] at ht
        unfold time at ht
        exact_mod_cast (by omega : i.val < j.val)
      let v : L.activeKeys i := ⟨y.val, hX i hxi⟩
      have surv : Survives s ops y.val d j := by
        apply survives_of_no_update (j := ⟨j, L.length_eq.symm ▸ j.isLt⟩) d ht y.property
        intro k hkj hdk hk
        change k < j.val at hkj
        let a : Fin rs.length := ⟨k, lt_trans hkj j.isLt⟩
        have hmem : (y.val, time a) ∈ physicalGrid X :=
          (mem_physicalGrid X _).mpr ⟨a, hk ▸ hraw a, rfl⟩
        have ha := le_colHeightBelow_of_mem hmem
          (show time a < time j by unfold time; dsimp [a]; omega)
        change time a ≤ d at ha
        exact (not_lt_of_ge ha) hdk
      have hkey : (L.label i v).val = key :=
        L.same.row_to_upper hi (L.length_eq.symm ▸ j.isLt) htx.le surv v.property
      have hcolumn : L.column i v = z := L.labeled.dateColumns.ordered.injective
        ((L.core_of_fits hi v (hkey.symm ▸ hyf)).trans
          ((congrArg (coreAddress rs) hkey).trans hz.symm))
      have hlift : (z, d) ∈ L.grid X hX := L.mem_grid.mpr ⟨i, ⟨y.val, hxi⟩, hcolumn.symm, htx⟩
      exact le_colHeightBelow_of_mem hlift ht
    · exact (le_of_not_gt hp).trans (colHeightBelow_nonneg ..)

/-- On pre-operation surviving keys `y : before s ops j`, `L.label j` agrees with
`L.same.stateEquiv j`. -/
theorem label_before (j : Fin rs.length) (y : before s ops j) :
    (L.same.stateEquiv j y).val =
      (L.label j ⟨y.val, Finset.mem_insert_of_mem y.property⟩).val :=
  L.same.agrees_before j (L.length_eq.symm ▸ j.isLt) y.property

private theorem address_nonraw (j : Fin rs.length) (x : L.activeKeys j)
    (hn : x.val ≠ (L.atOp j).key) :
    L.labeled.dateColumns.address (L.column j x) = coreAddress rs (L.label j x).val := by
  apply (L.labeled.rowEncoding j).address_of_ne (L.label j x).property
  rw [← L.label_endpoint]
  exact fun he => hn (congrArg Subtype.val ((L.label j).injective (Subtype.ext he)))

include hraw in
/-- Previous contact date on any non-request active column equals its physical date. -/
theorem height_nonraw (j : Fin rs.length) (x : L.activeKeys j) (hn : x.val ≠ (L.atOp j).key) :
    colHeightBelow (L.grid X hX) (L.column j x) (time j) =
      colHeightBelow (physicalGrid X) x.val (time j) := by
  let y : before s ops j := ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hn⟩
  apply L.height_core hX hraw j y
  rw [L.label_before, L.address_nonraw j x hn]

include hraw in
private theorem ray (j : Fin rs.length) (x : L.activeKeys j) (hn : x.val ≠ (L.atOp j).key)
    {z : Fin rs.length} (hz : keyBetween (L.labeled.request j) (L.column j x) z)
    (hp : 0 < colHeightBelow (L.grid X hX) z (time j)) :
    ∃ w : before s ops j, keyBetween (L.atOp j).key x.val w.val ∧
      colHeightBelow (L.grid X hX) z (time j) = colHeightBelow (physicalGrid X) w.val (time j) ∧
      (z ≠ L.column j x → w.val ≠ x.val) := by
  let c := L.labeled.dateColumns
  let a : L.activeKeys j := ⟨(L.atOp j).key, Finset.mem_insert_self ..⟩
  have ha : c.address (L.labeled.request j) / 2 = rs[j].key :=
    (L.labeled.rowEncoding j).request_key
  have hx := L.address_nonraw j x hn
  have range := c.key_range ha hx hz
  have fat := L.labeled.fitsAt j j.isLt (L.label j x).property
  have fraw := L.labeled.fitsAt j j.isLt (Finset.mem_insert_self rs[j].key rs[j].before)
  have fit : Fits (c.address z / 2) (rs.length - j.val) := by
    unfold Fits at *
    obtain ⟨hl, hh⟩ := range
    rcases le_total rs[j].key (L.label j x).val with he | he
    · rw [min_eq_left he] at hl; rw [max_eq_right he] at hh; omega
    · rw [min_eq_right he] at hl; rw [max_eq_left he] at hh; omega
  obtain ⟨hm, ht⟩ := colHeightBelow_mem_of_pos hp
  obtain ⟨w, _, hw⟩ := L.point_of_fits hX ht hm fit
  have hheight := L.height_core hX hraw j w hw
  let v : L.activeKeys j := ⟨w.val, Finset.mem_insert_of_mem w.property⟩
  have hkey : c.address z / 2 = (L.label j v).val := by
    rw [← L.label_before]
    exact hw ▸ c.core_key _
  have hleft : (L.label j a).val = rs[j].key := L.label_endpoint j
  rw [hkey, ← hleft] at range
  have hbetween : keyBetween a.val x.val v.val := by
    simpa only [keyBetween, min_le_iff, le_max_iff, Subtype.coe_le_coe, (L.label j).le_iff_le]
      using range
  refine ⟨w, hbetween, hheight, ?_⟩
  intro hne he
  have hvx : v = x := Subtype.ext he
  apply hne (c.ordered.injective _)
  rw [L.label_before] at hw
  exact hw.trans ((congrArg (fun q => coreAddress rs (L.label j q).val) hvx).trans hx.symm)

include hraw in
/-- Physical weak previous-date dominance transfers to `WeakPreviousRecord` on the lifted grid. -/
theorem weakRecord (j : Fin rs.length) (x : L.activeKeys j) (hn : x.val ≠ (L.atOp j).key)
    (hw : ∀ w ∈ before s ops j, keyBetween (L.atOp j).key x.val w →
      colHeightBelow (physicalGrid X) w (time j) ≤
        colHeightBelow (physicalGrid X) x.val (time j)) :
    WeakPreviousRecord (L.grid X hX) (L.labeled.request j) (L.column j x) (time j) := by
  intro z hz
  rw [L.height_nonraw hX hraw j x hn]
  by_cases hp : 0 < colHeightBelow (L.grid X hX) z (time j)
  · obtain ⟨w, hr, hd, _⟩ := L.ray hX hraw j x hn hz hp
    exact hd.le.trans (hw w w.property hr)
  · exact (le_of_not_gt hp).trans (colHeightBelow_nonneg ..)

include hraw in
/-- Physical strict previous-date dominance transfers to `StrictPreviousRecord` on the lifted
grid. -/
theorem strictRecord (j : Fin rs.length) (x : L.activeKeys j) (hn : x.val ≠ (L.atOp j).key)
    (hp : 0 < colHeightBelow (physicalGrid X) x.val (time j))
    (hw : ∀ w ∈ before s ops j, keyBetween (L.atOp j).key x.val w → w ≠ x.val →
      colHeightBelow (physicalGrid X) w (time j) <
        colHeightBelow (physicalGrid X) x.val (time j)) :
    StrictPreviousRecord (L.grid X hX) (L.labeled.request j) (L.column j x) (time j) := by
  have he := L.height_nonraw hX hraw j x hn
  refine ⟨fun eq =>
    hn (congrArg Subtype.val (L.column_injective j (eq.trans (L.column_endpoint j).symm))),
    he ▸ hp, ?_⟩
  intro z hz hne
  rw [he]
  by_cases hl : 0 < colHeightBelow (L.grid X hX) z (time j)
  · obtain ⟨w, hr, hd, hdiff⟩ := L.ray hX hraw j x hn hz hl
    exact hd.trans_lt (hw w w.property hr (hdiff hne))
  · exact (le_of_not_gt hl).trans_lt hp

end Dates

end Lift

end Cslib.DataStructure.SplayTree.Deque.Physical
