/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Deque.Lifetime
public import CslibFrontier.DataStructure.SplayTree.Deque.StampedSplay
public import CslibFrontier.DataStructure.SplayTree.Geometry.MarkedTrace

/-!
# Date-column mapping, row encoding, and date-agreement updates

This module defines `DateColumns` (pairing a strictly ordered column-address map with the twin
lifetime core function), `DateColumns.Agrees` (relating `colHeightBelow` to stamped splay tree
dates), `DateColumns.RowEncoding` (compiling visited tree paths into `Geometry.MarkedRow`s),
and the inductive agreement-preservation theorem `DateColumns.RowEncoding.agrees_next` reusing
`Geometry.colHeightBelow_add_visit`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Deque.DateColumns`, `DateColumns.Agrees`: column-address
  structure and positive-date agreement predicate on stamped trees.
* `Cslib.DataStructure.SplayTree.Deque.DateColumns.RowEncoding`,
  `DateColumns.RowEncoding.column`, `DateColumns.RowEncoding.record`: per-row map from
  signed lifetime keys to `Fin n` columns and `Geometry.MarkedRow` compilation.
* `Cslib.DataStructure.SplayTree.Deque.Labeled.dateColumns`,
  `Cslib.DataStructure.SplayTree.Deque.Labeled.rowEncoding`: concrete instantiations for any
  signed `Labeled` trace.

## Main results

* `Cslib.DataStructure.SplayTree.Deque.DateColumns.visible_of_dominates`: `Agrees` plus
  node-domination implies `WeakPreviousRecord` and (for unflagged positive dates)
  `StrictPreviousRecord`.
* `Cslib.DataStructure.SplayTree.Deque.DateColumns.RowEncoding.marks_card`,
  `DateColumns.RowEncoding.charged_card_le`: exact mark count and potential charge bound.
* `Cslib.DataStructure.SplayTree.Deque.DateColumns.RowEncoding.agrees_next`: batch row
  insertion preserves `DateColumns.Agrees` via `Geometry.colHeightBelow_add_visit`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Deque

open Cslib.DataStructure.SearchTree (inorder)
open Cslib.DataStructure.SplayTree.Geometry

variable {n : ℕ}

/-! ### Date columns and positive-date agreement -/

/-- Column-address map and lifetime core function for encoding a signed lifetime trace into
`Fin n`. -/
structure DateColumns (n : ℕ) where
  /-- Strictly increasing integer address assigned to each grid column. -/
  address : Fin n → ℤ
  /-- Column addresses strictly preserve `Fin n` order. -/
  ordered : StrictMono address
  /-- Primary column address representing signed lifetime `k`. -/
  core : ℤ → ℤ
  /-- Each lifetime's core address lies in `[2 * k, 2 * k + 1]`. -/
  core_bounds (k : ℤ) : 2 * k ≤ core k ∧ core k ≤ 2 * k + 1

namespace DateColumns

variable (c : DateColumns n)

/-- Positive-height columns within the remaining lifetime window are precisely the core columns of
live entries in `u`, with column heights matching `e.date`. -/
@[expose] def Agrees (past : History n) (t rem : ℕ) (u : BinaryTree (Entry ℤ)) : Prop :=
  (∀ x e, e ∈ inorder u → c.address x = c.core e.key → colHeightBelow past x t = e.date) ∧
  (∀ x, Fits (c.address x / 2) rem → 0 < colHeightBelow past x t →
    ∃ e ∈ inorder u, c.address x = c.core e.key)

/-- Empty histories agree with any initial tree whose node timestamps are all `0`. -/
theorem agrees_empty (t rem : ℕ) (u : BinaryTree (Entry ℤ))
    (hz : ∀ e ∈ inorder u, e.date = 0) : c.Agrees ∅ t rem u := by
  have hh (x : Fin n) : colHeightBelow ∅ x t = 0 := by
    simp [colHeightBelow, colRowsBelow]
  exact ⟨fun x e he _ => by simp [hh, hz _ he], fun x _ hp => by simp [hh] at hp⟩

/-- Dividing a core address by `2` recovers the lifetime key `k`. -/
theorem core_key (k : ℤ) : c.core k / 2 = k := by
  have h := c.core_bounds k
  omega

/-- Numerical key interval covered by `keyBetween a x`. -/
theorem key_range {a x z : Fin n} {k v : ℤ} (hk : c.address a / 2 = k)
    (hv : c.address x = c.core v) (hz : keyBetween a x z) :
    min k v ≤ c.address z / 2 ∧ c.address z / 2 ≤ max k v := by
  have hx : c.address x / 2 = v := hv ▸ c.core_key v
  rcases le_total a x with hal | hal
  · rw [keyBetween, min_eq_left hal, max_eq_right hal] at hz
    have h₁ := c.ordered.monotone hz.1
    have h₂ := c.ordered.monotone hz.2
    omega
  · rw [keyBetween, min_eq_right hal, max_eq_left hal] at hz
    have h₁ := c.ordered.monotone hz.1
    have h₂ := c.ordered.monotone hz.2
    omega

/-- Any column strictly different from `x` on `keyBetween a x` has either height zero or belongs
to another live entry of `u` in the same key interval. -/
private theorem ray_cases {past : History n} {t rem : ℕ} {u : BinaryTree (Entry ℤ)}
    (h : c.Agrees past t rem u) {a x z : Fin n} {k : ℤ} {v : Entry ℤ}
    (hk : c.address a / 2 = k) (hx : c.address x = c.core v.key)
    (hfit : Fits k rem) (hvfit : Fits v.key rem)
    (hz : keyBetween a x z) (hne : z ≠ x) :
    colHeightBelow past z t = 0 ∨ ∃ e ∈ inorder u,
      e.key ≠ v.key ∧ min k v.key ≤ e.key ∧ e.key ≤ max k v.key ∧
      colHeightBelow past z t = e.date := by
  by_cases hpos : 0 < colHeightBelow past z t
  · have hr := c.key_range hk hx hz
    have hzfit : Fits (c.address z / 2) rem := by unfold Fits at *; omega
    obtain ⟨e, he, ha⟩ := h.2 z hzfit hpos
    have hekey : c.address z / 2 = e.key := ha ▸ c.core_key e.key
    refine .inr ⟨e, he, ?_, by omega, by omega, h.1 z e he ha⟩
    intro heq
    exact hne (c.ordered.injective (ha.trans ((congrArg c.core heq).trans hx.symm)))
  · exact .inl (le_antisymm (le_of_not_gt hpos) (colHeightBelow_nonneg _ _ _))

/-- Domination across the request interval on `u` yields `WeakPreviousRecord`, and
`StrictPreviousRecord` whenever the node has a positive date and is ineligible. -/
theorem visible_of_dominates {past : History n} {t rem : ℕ} {u : BinaryTree (Entry ℤ)}
    (h : c.Agrees past t rem u) {a x : Fin n} {k : ℤ} {v : Entry ℤ}
    (hk : c.address a / 2 = k) (hx : c.address x = c.core v.key)
    (hv : v ∈ inorder u) (hne : x ≠ a) (hfit : Fits k rem) (hvfit : Fits v.key rem)
    (dominates : ∀ e ∈ inorder u, e.key ≠ v.key → min k v.key ≤ e.key →
      e.key ≤ max k v.key → Dominates v e) :
    WeakPreviousRecord past a x t ∧
      (0 < colHeightBelow past x t → v.eligible = false → StrictPreviousRecord past a x t) := by
  have height := h.1 x v hv hx
  have bound (z) (hz : keyBetween a x z) (hd : z ≠ x) :
      colHeightBelow past z t ≤ v.date ∧
        (0 < v.date → v.eligible = false → colHeightBelow past z t < v.date) := by
    rcases c.ray_cases h hk hx hfit hvfit hz hd with h0 | ⟨e, he, hne', hlo, hhi, hdate⟩
    · rw [h0]
      exact ⟨Int.natCast_nonneg v.date, fun hp _ => by exact_mod_cast hp⟩
    · obtain ⟨hle, hflag⟩ := dominates _ he hne' hlo hhi
      rw [hdate]
      refine ⟨by exact_mod_cast hle, fun hp hf => ?_⟩
      have hlt : e.date < v.date := lt_of_le_of_ne hle fun eq => by
        have := hflag hp eq
        simp_all
      exact_mod_cast hlt
  constructor
  · intro z hz
    rcases eq_or_ne z x with rfl | hd
    · rfl
    · rw [height]
      exact (bound _ hz hd).1
  · intro hp hf
    refine ⟨hne, hp, fun z hz hd => ?_⟩
    rw [height] at hp ⊢
    exact (bound _ hz hd).2 (by exact_mod_cast hp) hf

/-! ### Row encoding and marked rows -/

/-- Per-row map sending `r.key` to `request` and each active lifetime to its core column. -/
structure RowEncoding (c : DateColumns n) (r : LifetimeRow) where
  /-- Grid column corresponding to `r`'s operation address. -/
  request : Fin n
  /-- Core grid column assigned to each active lifetime label. -/
  first : ℤ → Fin n
  /-- `request` realizes `r.raw`. -/
  request_address : c.address request = r.raw
  /-- `first k` realizes `c.core k` for every `k ∈ r.live`. -/
  first_address : ∀ k ∈ r.live, c.address (first k) = c.core k
  /-- On a push, the newly born lifetime's core address equals `r.raw`. -/
  birth_core : r.op.isPush = true → c.core r.key = r.raw

namespace RowEncoding

variable {c : DateColumns n} {r : LifetimeRow} (E : c.RowEncoding r)

/-- Map `r.key` to `E.request` and every other lifetime to `E.first k`. -/
@[expose] def column (k : ℤ) : Fin n :=
  if k = r.key then E.request else E.first k

/-- `E.column` sends the row endpoint `r.key` to `E.request`. -/
@[simp] theorem column_endpoint : E.column r.key = E.request := by
  simp [column]

/-- Every active lifetime key distinct from `r.key` maps to its core column address. -/
theorem address_of_ne {k : ℤ} (hk : k ∈ r.live) (hne : k ≠ r.key) :
    c.address (E.column k) = c.core k := by
  simpa [column, hne] using E.first_address k hk

/-- Every surviving lifetime key maps to its core column address. -/
theorem address_of_survivor {k : ℤ} (hk : k ∈ r.live)
    (hs : k ≠ r.key ∨ r.op.isPush = true) : c.address (E.column k) = c.core k := by
  by_cases he : k = r.key
  · subst k
    rw [E.column_endpoint, E.request_address, E.birth_core (hs.resolve_left (not_not_intro rfl))]
  · exact E.address_of_ne hk he

/-- Dividing `c.address E.request` by `2` recovers `r.key`. -/
theorem request_key : c.address E.request / 2 = r.key := by
  rw [E.request_address]
  unfold LifetimeRow.raw
  split <;> omega

/-- Dividing `c.address (E.column k)` by `2` recovers any active key `k ∈ r.live`. -/
theorem decode {k : ℤ} (hk : k ∈ r.live) : c.address (E.column k) / 2 = k := by
  by_cases he : k = r.key
  · simpa [he] using E.request_key
  · rw [E.address_of_ne hk he, c.core_key]

/-- `E.column` is injective on active lifetime keys in `r.live`. -/
theorem key_injective {k z : ℤ} (hk : k ∈ r.live) (hz : z ∈ r.live)
    (he : E.column k = E.column z) : k = z :=
  (E.decode hk).symm.trans ((congrArg (fun x => c.address x / 2) he).trans (E.decode hz))

/-- Compile a visited path of stamped entries into a `Geometry.MarkedRow`, charging only entries
with `eligible = true`. -/
@[expose] def record (path : List (Entry ℤ)) : MarkedRow n where
  request := E.request
  marks := ((path.map Entry.key).map E.column).toFinset
  charged := (((path.filter Entry.eligible).map Entry.key).map E.column).toFinset

private theorem mem_marks (path : List (Entry ℤ)) {x : Fin n} :
    x ∈ (E.record path).marks ↔ ∃ e ∈ path, E.column e.key = x := by
  simp [record]

private theorem mem_charged (path : List (Entry ℤ)) {x : Fin n} :
    x ∈ (E.record path).charged ↔ ∃ e ∈ path, e.eligible = true ∧ E.column e.key = x := by
  simp only [record, List.mem_toFinset, List.mem_map, List.mem_filter]
  grind

/-- Exact cardinality of `(E.record path).marks` when path keys are live and distinct. -/
theorem marks_card (path : List (Entry ℤ)) (hne : (path.map Entry.key).Nodup)
    (hlive : ∀ e ∈ path, e.key ∈ r.live) : (E.record path).marks.card = path.length := by
  have live (k : ℤ) (hk : k ∈ path.map Entry.key) : k ∈ r.live := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact hlive e he
  have hn := hne.map_on (f := E.column) fun x hx y hy => E.key_injective (live x hx) (live y hy)
  simpa [record] using List.toFinset_card_of_nodup hn

/-- Number of charged columns in `E.record path` is bounded by `pathFlags path`. -/
theorem charged_card_le (path : List (Entry ℤ)) :
    (E.record path).charged.card ≤ pathFlags path := by
  rw [← length_filter_eligible]
  unfold record
  simpa using List.toFinset_card_le (((path.filter Entry.eligible).map Entry.key).map E.column)

/-- Eligible entries on `path` appear in `(E.record path).charged`. -/
theorem charged_of_eligible {path : List (Entry ℤ)} {e : Entry ℤ} (he : e ∈ path)
    (hp : e.eligible = true) : E.column e.key ∈ (E.record path).charged :=
  (E.mem_charged _).mpr ⟨e, he, hp, rfl⟩

private theorem core_mem_marks_iff (path : List (Entry ℤ)) (hlive : ∀ e ∈ path, e.key ∈ r.live)
    {x : Fin n} {k : ℤ} (ha : c.address x = c.core k) (hne : k ≠ r.key) :
    x ∈ (E.record path).marks ↔ k ∈ path.map Entry.key := by
  rw [E.mem_marks]
  constructor
  · rintro ⟨e, he, rfl⟩
    have hk := E.decode (hlive _ he)
    rw [ha, c.core_key] at hk
    exact List.mem_map.mpr ⟨_, he, hk.symm⟩
  · rintro hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact ⟨_, he, c.ordered.injective ((E.address_of_ne (hlive _ he) hne).trans ha.symm)⟩

/-- Every non-request mark corresponds to a live non-endpoint entry mapped to its core column. -/
theorem marked_nonrequest {path : List (Entry ℤ)} {x : Fin n} (hx : x ∈ (E.record path).marks)
    (hne : x ≠ E.request) (hlive : ∀ e ∈ path, e.key ∈ r.live) :
    ∃ e ∈ path, e.key ≠ r.key ∧ c.address x = c.core e.key ∧ E.column e.key = x := by
  obtain ⟨e, he, rfl⟩ := (E.mem_marks _).mp hx
  have hk : e.key ≠ r.key := fun h => hne (h ▸ E.column_endpoint)
  exact ⟨_, he, hk, E.address_of_ne (hlive _ he) hk, rfl⟩

private theorem survives {k : ℤ} (hk : k ∈ r.after) : k ≠ r.key ∨ r.op.isPush = true := by
  cases hp : r.op.isPush
  · exact .inl (by
      simpa [LifetimeRow.after, LifetimeRow.cmd, KeyedOp.next, hp] using (Finset.mem_erase.mp
        (show k ∈ r.before.erase r.key by
          simpa [LifetimeRow.after, LifetimeRow.cmd, KeyedOp.next, hp] using hk)).1)
  · exact .inr rfl

/-- Batch row insertion of `(E.record path).marks` at time `t` preserves `DateColumns.Agrees`. -/
theorem agrees_next {past : History n} {t rem : ℕ} {u u' : BinaryTree (Entry ℤ)}
    (h : c.Agrees past t (rem + 1) u) (hb : HistoryBelow past t) (hd : EndpointData r rem)
    (path : List (Entry ℤ)) (hlive : ∀ e ∈ path, e.key ∈ r.live)
    (hr : r.key ∈ path.map Entry.key)
    (oldKeys : ∀ e ∈ inorder u, e.key ∈ r.before)
    (newKeys : ∀ k, k ∈ r.after ↔ ∃ e ∈ inorder u', e.key = k)
    (sameDate : ∀ e ∈ inorder u', (r.op.isPush = true ∧ e.key = r.key ∧ e.date = t) ∨
      ∃ old ∈ inorder u, old.key = e.key ∧
        e.date = if e.key ∈ path.map Entry.key then t else old.date) :
    c.Agrees (addRow past (E.record path).marks t) (t + 1) rem u' := by
  have core_after {x : Fin n} {k : ℤ} (ha : c.address x = c.core k) (hk : k ∈ r.after) :
      x ∈ (E.record path).marks ↔ k ∈ path.map Entry.key := by
    rcases eq_or_ne k r.key with rfl | hne
    · have hp := (survives hk).resolve_left (not_not_intro rfl)
      have he : E.request = x := c.ordered.injective
        (E.request_address.trans ((E.birth_core hp).symm.trans ha.symm))
      obtain ⟨e, hem, hek⟩ := List.mem_map.mp hr
      exact ⟨fun _ => hr, fun _ =>
        (E.mem_marks path).mpr ⟨e, hem, by rw [hek, E.column_endpoint, he]⟩⟩
    · exact E.core_mem_marks_iff path hlive ha hne
  constructor
  · intro x e he ha
    have hk := (newKeys e.key).mpr ⟨e, he, rfl⟩
    rw [colHeightBelow_add_visit hb]
    simp only [core_after ha hk]
    rcases sameDate _ he with ⟨_, heq, hdate⟩ | ⟨old, ho, heq, hdate⟩
    · rw [heq, ite_eq_left hr, hdate]
    · rw [hdate]
      split_ifs with hvis
      · rfl
      · exact h.1 x old ho (ha.trans (congrArg c.core heq).symm)
  · intro x hfit hpos
    rw [colHeightBelow_add_visit hb] at hpos
    split_ifs at hpos with hx
    · obtain ⟨e, he, rfl⟩ := (E.mem_marks _).mp hx
      have live := hlive _ he
      rw [E.decode live] at hfit
      have hk := (hd.next live).resolve_right (not_not_intro hfit)
      obtain ⟨z, hz, heq⟩ := (newKeys e.key).mp hk
      exact ⟨z, hz, (E.address_of_survivor live (survives hk)).trans (congrArg c.core heq).symm⟩
    · obtain ⟨old, ho, ha⟩ := h.2 x (hfit.mono (Nat.le_succ _)) hpos
      have hdec : c.address x / 2 = old.key := ha ▸ c.core_key old.key
      rw [hdec] at hfit
      have hk := (hd.next (Finset.mem_insert_of_mem (oldKeys _ ho))).resolve_right
        (not_not_intro hfit)
      obtain ⟨z, hz, heq⟩ := (newKeys old.key).mp hk
      exact ⟨z, hz, ha.trans (congrArg c.core heq).symm⟩

end RowEncoding

end DateColumns

/-! ### Canonical `DateColumns` and `RowEncoding` for `Labeled` traces -/

namespace Labeled

variable {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs)

/-- Canonical `DateColumns` induced by `h.book` and `coreAddress rs`. -/
@[expose] noncomputable def dateColumns : DateColumns rs.length where
  address x := (h.book x).val
  ordered _ _ lt := h.book.strictMono lt
  core := coreAddress rs
  core_bounds := core_range rs

/-- Canonical `RowEncoding` at step `i` of a `Labeled` trace. -/
@[expose] noncomputable def rowEncoding (i : Fin rs.length) : h.dateColumns.RowEncoding rs[i] where
  request := h.request i
  first k := if hk : coreAddress rs k ∈ addresses rs then h.book.symm ⟨_, hk⟩ else h.request i
  request_address := h.book_request i
  first_address k hk := by
    have hm := h.core_mem i i.isLt hk
    simp [dateColumns, hm]
  birth_core hp := by
    have raw : rs[i.val].raw ∈ addresses rs := raw_mem (List.getElem_mem _)
    change rs[i.val].op.isPush = true at hp
    simp only [LifetimeRow.raw, hp, ↓reduceIte, add_zero] at raw
    change coreAddress rs rs[i.val].key = rs[i.val].raw
    simp [LifetimeRow.raw, hp, coreAddress, raw]

/-- Canonical `rowEncoding i` uses `h.request i` as its request column. -/
@[simp] theorem rowEncoding_request (i : Fin rs.length) :
    (h.rowEncoding i).request = h.request i := rfl

end Labeled

end Cslib.DataStructure.SplayTree.Deque
