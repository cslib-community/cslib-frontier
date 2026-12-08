/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.AccessLemma
public import CslibFrontier.DataStructure.SplayTree.SplayVisibility
public import CslibFrontier.DataStructure.SplayTree.Geometry.MarkedTrace
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear

/-!
# Certified search traces and linear cost bounds for stamped splay executions

This module links `SplayTree.splay` / `SplayTree.splaySeqRotations` to
`Geometry.MarkedRow` traces and derives the `Fin n` linear bound on search-path
visits (`splaySeqRotations xs t + xs.length`):

1. **`RowFacts` and `SearchCertificate`** (`exists_search_cost_bound`): converts
   a certified search trace into a weakly visible history `G` with `G.card ≤
   32 * (2 * rows.length + n + (strictlyVisible (rows.map MarkedRow.request)
   G).card)`, yielding a uniform `O_s(rows.length)` bound when `(rows.map
   MarkedRow.request).length = n` and the requests avoid a pattern of size `s`
   (allowing repeated requests).
2. **`markedSearchRow`, `search_step_balance`, `search_step_facts_of_closed`**:
   constructs each `MarkedRow` from a stamped `Spine` and discharges both the
   potential inequality (`factor 32`) and the visibility facts.
3. **`exists_certified_search_rows`**:
   inductively compiles any `SplayTree.splaySeq` run on a full `Ordered` tree
   into a `SearchCertificate` whose total mark count equals
   `splaySeqRotations X t + X.length`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Stamped.RowFacts`, `SearchCertificate`:
  per-row and inductive visibility/potential certificates for search traces.
* `Cslib.DataStructure.SplayTree.Stamped.markedSearchRow`: `MarkedRow` induced
  by a single stamped `Spine`.

## Main results

* `Cslib.DataStructure.SplayTree.Stamped.exists_search_cost_bound`: uniform
  `O_s(n)` cost bound for `SearchCertificate`.
* `Cslib.DataStructure.SplayTree.Stamped.search_step_balance`,
  `search_step_facts_of_closed`: reusable single-step potential and visibility
  lemmas.
* `Cslib.DataStructure.SplayTree.Stamped.exists_certified_search_rows`:
  compilation of `splaySeq` into a certified row trace.
-/

public section

namespace Cslib.DataStructure.SplayTree.Stamped

open Cslib.PermutationPattern
open Cslib.DataStructure.SearchTree (inorder elements Ordered mem_inorder_iff_mem_elements)
open Cslib.DataStructure.SplayTree.Geometry

variable {n : ℕ}

/-! ### Search certificates and weakly visible counting -/

/-- Rowwise visibility and charging invariants for a splay search trace: every
mark is a weak previous-date record, and every charged mark is a mark that is
either the request, a first positive visit, or a strict previous-date record. -/
@[expose] def RowFacts (G : History n) (t : ℕ) (r : MarkedRow n) : Prop :=
  (∀ x ∈ r.marks, x ≠ r.request → WeakPreviousRecord G r.request x t) ∧
  (∀ x ∈ r.charged, x ∈ r.marks ∧
    (x = r.request ∨ colHeightBelow G x t = 0 ∨ StrictPreviousRecord G r.request x t))

/-- Inductive certificate bundling `RowFacts` with an amortized `32`-for-`1`
mark budget across a trace of `MarkedRow n`. -/
@[expose] def SearchCertificate (past : History n) (t credit : ℕ) : List (MarkedRow n) → Prop
  | [] => True
  | r :: rs =>
      RowFacts past t r ∧ ∃ available,
        r.marks.card + 2 * available ≤ 2 * credit + 32 * (1 + r.charged.card) ∧
        SearchCertificate (addRow past r.marks t) (t + 1) available rs

private theorem row_facts {past : History n} {t credit : ℕ} {rows : List (MarkedRow n)}
    (h : SearchCertificate past t credit rows) (k : ℕ) (hk : k < rows.length) :
    RowFacts (MarkedRow.history past t rows) (t + k) rows[k] := by
  induction rows generalizing past t credit k with
  | nil => simp at hk
  | cons r rs ih =>
      obtain ⟨head, av, _, tail⟩ := h
      cases k with
      | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero, RowFacts, WeakPreviousRecord,
            StrictPreviousRecord, MarkedRow.height_before]
          exact head
      | succ k =>
          have hrec := ih tail k (by simpa using hk)
          simpa only [MarkedRow.history, List.map_cons, historyFromTrace, List.getElem_cons_succ,
            Nat.add_right_comm t 1 k, Nat.add_assoc] using hrec

private theorem weaklyVisible_search_history (rows : List (MarkedRow n))
    (h : SearchCertificate ∅ 1 0 rows) :
    WeaklyVisible (rows.map MarkedRow.request) (MarkedRow.history ∅ 1 rows) := by
  intro p hp
  obtain hp | ⟨k, hk, hx, ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
  · exact (Finset.notMem_empty _ hp).elim
  simp only [List.length_map, List.getElem_map] at hk hx ⊢
  refine ⟨k, hk, by omega, fun hne => ?_⟩
  rw [ht]
  exact (row_facts h k hk).1 _ hx hne

private theorem amortized_marks_le {past : History n} {t credit : ℕ} {rows : List (MarkedRow n)}
    (h : SearchCertificate past t credit rows) :
    (rows.map (fun r => r.marks.card)).sum ≤
      2 * credit + 32 * (rows.length + (rows.map (fun r => r.charged.card)).sum) := by
  induction rows generalizing past t credit with
  | nil => simp
  | cons r rs ih =>
      obtain ⟨_, av, step, tail⟩ := h
      have := ih tail
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem first_marks_le {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) :
    (G.filter fun p => colHeightBelow G p.1 p.2 = 0).card ≤ n := by
  let A := G.filter fun p => colHeightBelow G p.1 p.2 = 0
  have excl (p q : Point n) (hp : p ∈ A) (hq : q ∈ A) (heq : p.1 = q.1)
      (hlt : p.2 < q.2) : False := by
    have hpg := (Finset.mem_filter.mp hp).1
    have hp' : (q.1, p.2) ∈ G := by simpa only [← heq] using hpg
    have lo := (hG.row_bounds hpg).1
    have le : p.2 ≤ colHeightBelow G q.1 q.2 := le_colHeightBelow_of_mem hp' hlt
    have hz := (Finset.mem_filter.mp hq).2
    omega
  have hinj : Set.InjOn Prod.fst (A : Set (Point n)) := by
    intro p hp q hq heq
    rcases lt_trichotomy p.2 q.2 with lt | eq | gt
    · exact (excl p q hp hq heq lt).elim
    · exact Prod.ext heq eq
    · exact (excl q p hq hp heq.symm gt).elim
  exact (Finset.card_image_of_injOn hinj).ge.trans
    (by simpa using Finset.card_le_univ (A.image Prod.fst))

private theorem payers_le (rows : List (MarkedRow n)) (h : SearchCertificate ∅ 1 0 rows) :
    (rows.map (fun r => r.charged.card)).sum ≤
      rows.length + n +
        (strictlyVisible (rows.map MarkedRow.request) (MarkedRow.history ∅ 1 rows)).card := by
  classical
  let G := MarkedRow.history ∅ 1 rows
  let X := rows.map MarkedRow.request
  let F := G.filter fun p => colHeightBelow G p.1 p.2 = 0
  let P := historyFromTrace (∅ : History n) 1 (rows.map MarkedRow.charged)
  have sub : P ⊆ initialGrid X ∪ F ∪ strictlyVisible X G := by
    intro p hp
    obtain hp | ⟨k, hk, hx, ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
    · exact (Finset.notMem_empty _ hp).elim
    simp only [List.length_map, List.getElem_map] at hk hx
    obtain ⟨hm, pay⟩ := (row_facts h k hk).2 _ hx
    have hg : p ∈ G := (mem_historyFromTrace _ _ _ _).mpr
      (.inr ⟨k, by simpa using hk, by simpa using hm, ht⟩)
    have ht' : p.2 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hi : p ∈ initialGrid X
    · exact .inl (.inl hi)
    obtain eq | hz | hs := pay
    · exact .inl (.inl (mem_initialGrid_iff.mpr
        ⟨k, by simpa [X] using hk, Prod.ext (by simpa [X] using eq) ht'⟩))
    · exact .inl (.inr (Finset.mem_filter.mpr ⟨hg, by rwa [ht]⟩))
    · refine .inr (mem_strictlyVisible.mpr ⟨hg, k, by simpa [X] using hk, ht', ?_⟩)
      simpa only [X, List.getElem_map, ht] using hs
  have e := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have e' := Finset.card_union_le (initialGrid X) F
  have hf : F.card ≤ n := first_marks_le (weaklyVisible_search_history rows h)
  simp only [P, card_historyFromTrace (historyBelow_empty n 1), Finset.card_empty, zero_add,
    traceCost, List.map_map, Function.comp_def] at e
  rw [card_initialGrid] at e'
  have hl : X.length = rows.length := List.length_map _
  rw [hl] at e'
  change _ ≤ rows.length + n + (strictlyVisible X G).card
  omega

private theorem exists_weaklyVisible_of_certificate (rows : List (MarkedRow n))
    (cert : SearchCertificate ∅ 1 0 rows) :
    let G := MarkedRow.history ∅ 1 rows
    WeaklyVisible (rows.map MarkedRow.request) G ∧
      G.card = (rows.map (fun r => r.marks.card)).sum ∧
      G.card ≤ 32 * (2 * rows.length + n +
        (strictlyVisible (rows.map MarkedRow.request) G).card) := by
  have hcard : (MarkedRow.history ∅ 1 rows).card = (rows.map (fun r => r.marks.card)).sum := by
    simp only [MarkedRow.history, card_historyFromTrace (historyBelow_empty n 1),
      Finset.card_empty, zero_add, traceCost, List.map_map, Function.comp_def]
  have ha := amortized_marks_le cert
  have hp := payers_le rows cert
  exact ⟨weaklyVisible_search_history rows cert, hcard, by omega⟩

/-- One uniform constant works for all certified searches whose request list of
length `n` avoids a permutation pattern of size `s` (allowing repeated requests). -/
theorem exists_search_cost_bound (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {n : ℕ} (rows : List (MarkedRow n)),
      SearchCertificate ∅ 1 0 rows →
      (rows.map MarkedRow.request).length = n →
      AvoidsPermutation π (initialGrid (rows.map MarkedRow.request)) →
      (rows.map (fun r => r.marks.card)).sum ≤ C * rows.length := by
  obtain ⟨C, hC⟩ :=
    exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s 128
  refine ⟨C, fun π {n} rows cert hlen avoid => ?_⟩
  obtain ⟨hweak, hcard, hbudget⟩ := exists_weaklyVisible_of_certificate rows cert
  have hlen' : rows.length = n := by simpa only [List.length_map] using hlen
  have hu := card_representatives_le_length_add_twoDirectionProfile_one
    (rows.map MarkedRow.request) (MarkedRow.history ∅ 1 rows)
  simp only [List.length_map] at hu
  have hnat : (MarkedRow.history ∅ 1 rows).card ≤
      128 * ((rows.map MarkedRow.request).length +
        twoDirectionProfile (rows.map MarkedRow.request) 1 (MarkedRow.history ∅ 1 rows)) := by
    simp only [List.length_map]
    omega
  have bound := hC π n (rows.map MarkedRow.request) (MarkedRow.history ∅ 1 rows)
    hlen hweak avoid hnat
  simpa only [hcard, List.length_map] using bound

/-! ### Row construction and single-step accounting -/

/-- `MarkedRow` recording all keys on a stamped search path `s.path`, charging
date-boundary nodes and ineligible (`.leaf`) path nodes. -/
@[expose] def markedSearchRow (s : Spine (Entry (Fin n))) : MarkedRow n where
  request := s.focus.key
  marks := (s.path.map Entry.key).toFinset
  charged := ((boundaries s.focus s.frames).map Entry.key).toFinset ∪
    ((s.path.filter (fun e => !e.eligible)).map Entry.key).toFinset

private theorem boundaries_sublist {α : Type*} (c : Entry α) (fs : List (Frame (Entry α))) :
    (boundaries c fs).Sublist (fs.map Frame.entry) := by
  induction fs generalizing c with
  | nil => exact .slnil
  | cons f fs ih =>
      simp only [boundaries, List.map_cons]
      split
      · exact (ih f.entry).cons_cons _
      · exact (ih f.entry).cons _

private theorem boundaries_path {α : Type*} (s : Spine (Entry α)) :
    (boundaries s.focus s.frames).Sublist s.path :=
  (boundaries_sublist s.focus s.frames).cons _

private theorem ineligible_length {α : Type*} (p : List (Entry α)) :
    (p.filter (fun e => !e.eligible)).length + pathFlags p = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih =>
      cases he : e.eligible <;> simp_all [pathFlags] <;> omega

/-- Single-step potential and path-mark balance for `markedSearchRow s`. -/
theorem search_step_balance (s : Spine (Entry (Fin n))) (now : ℕ) (hv : Valid s.before)
    (hn : (s.path.map Entry.key).Nodup) :
    (markedSearchRow s).marks.card + 2 * potential (s.stampedAfter now) ≤
      2 * potential s.before + 32 * (1 + (markedSearchRow s).charged.card) := by
  have hb := (boundaries_path s).map Entry.key
  have hi := (List.filter_sublist (p := fun e : Entry (Fin n) => !e.eligible)
    (l := s.path)).map Entry.key
  have lb := List.toFinset_card_of_nodup (hn.sublist hb)
  have li := List.toFinset_card_of_nodup (hn.sublist hi)
  simp only [List.length_map] at lb li
  have en := ineligible_length s.path
  have bc : (boundaries s.focus s.frames).length ≤ (markedSearchRow s).charged.card :=
    lb ▸ Finset.card_le_card (Finset.subset_union_left (s₂ := _))
  have ic : (s.path.filter (fun e => !e.eligible)).length ≤ (markedSearchRow s).charged.card :=
    li ▸ Finset.card_le_card (Finset.subset_union_right (s₁ := _))
  have z := zigzags_le_boundaries _ _ (chain_of_valid hv)
  change s.zigzags + _ ≤ _ at z
  have balance := s.potential_balance now
  have marks : (markedSearchRow s).marks.card = s.path.length :=
    (List.toFinset_card_of_nodup hn).trans (List.length_map _)
  omega

/-- Under `Ordered`, `ClosedInterval`, `Valid`, and column-height agreement, `markedSearchRow s`
satisfies `RowFacts past now`. -/
theorem search_step_facts_of_closed {now : ℕ} {past : History n}
    {t : BinaryTree (Entry (Fin n))} {x : Fin n} {s : Spine (Entry (Fin n))}
    (ht : Ordered (t.map Entry.key)) (hc : ClosedInterval (t.map Entry.key)) (hv : Valid t)
    (hd : ∀ e ∈ inorder t, (e.date : ℤ) = colHeightBelow past e.key now)
    (hl : locate Entry.key x [] t = some s) : RowFacts past now (markedSearchRow s) := by
  have focus := locate_focus Entry.key x [] t hl
  have vis := locate_visibility_of_closed t x ht hc hv hd hl
  have before : s.before = t := locate_before Entry.key x [] t hl
  have ep (e : Entry (Fin n)) (he : e ∈ s.path) : e ∈ inorder t := by
    rw [← before]
    exact s.inorder_perm_path_offPath.mem_iff.mpr (List.mem_append_left _ he)
  change (∀ y ∈ (s.path.map Entry.key).toFinset, y ≠ s.focus.key →
      WeakPreviousRecord past s.focus.key y now) ∧ _
  rw [focus]
  constructor
  · intro y hy h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact (vis.1 e he h).1
  · intro y hy
    change y ∈ (_ : Finset (Fin n)) ∪ _ at hy
    have conclude (e : Entry (Fin n)) (he : e ∈ s.path)
        (pay : e.key = x ∨ e.date = 0 ∨ StrictPreviousRecord past x e.key now) :
        e.key ∈ (markedSearchRow s).marks ∧
          (e.key = (markedSearchRow s).request ∨ colHeightBelow past e.key now = 0 ∨
            StrictPreviousRecord past (markedSearchRow s).request e.key now) := by
      refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, he, rfl⟩), ?_⟩
      change e.key = s.focus.key ∨ _ ∨ StrictPreviousRecord past s.focus.key e.key now
      rw [focus, ← hd e (ep e he)]
      simpa only [Nat.cast_eq_zero] using pay
    rcases Finset.mem_union.mp hy with hb | hi
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact conclude e ((boundaries_path s).subset he) (.inr (vis.2 e he))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      obtain ⟨he, hf⟩ := List.mem_filter.mp he
      apply conclude e he
      by_cases hx : e.key = x
      · exact .inl hx
      by_cases hz : e.date = 0
      · exact .inr (.inl hz)
      have leaf : e.role = .leaf := by
        cases h : e.role <;> simp_all [Entry.eligible, Role.eligible]
      exact .inr (.inr ((vis.1 e he hx).2 (by omega) leaf))

/-! ### Stamped execution and `SplayTree.splaySeq` correspondence -/

private theorem closedInterval_of_elements_eq {t t' : BinaryTree (Fin n)}
    (heq : elements t' = elements t) (hc : ClosedInterval t) : ClosedInterval t' := by
  intro a ha b hb y hy
  rw [mem_inorder_iff_mem_elements, heq] at ha hb ⊢
  exact mem_inorder_iff_mem_elements.mp
    (hc a (mem_inorder_iff_mem_elements.mpr ha) b (mem_inorder_iff_mem_elements.mpr hb) y hy)

private theorem certified_rows_of_steps
    (record : Spine (Entry (Fin n)) → MarkedRow n)
    (request : ∀ s, (record s).request = s.focus.key)
    (marks : ∀ s, (record s).marks = (s.path.map Entry.key).toFinset)
    (facts : ∀ {u : BinaryTree (Entry (Fin n))} {H : History n} {now : ℕ} {x} {s},
      Ordered (u.map Entry.key) → ClosedInterval (u.map Entry.key) → Valid u →
      (∀ e ∈ inorder u, (e.date : ℤ) = colHeightBelow H e.key now) →
      locate Entry.key x [] u = some s → RowFacts H now (record s))
    (balance : ∀ (s : Spine (Entry (Fin n))) (now : ℕ), Valid s.before →
      (s.path.map Entry.key).Nodup →
      (record s).marks.card + 2 * potential (s.stampedAfter now) ≤
        2 * potential s.before + 32 * (1 + (record s).charged.card))
    (X : List (Fin n)) (T : BinaryTree (Fin n)) (ht : Ordered T) (hc : ClosedInterval T)
    (hX : ∀ x ∈ X, x ∈ elements T)
    (u : BinaryTree (Entry (Fin n))) (now : ℕ) (H : History n)
    (he : u.map Entry.key = T) (hv : Valid u) (ho : Older now u) (hb : HistoryBelow H now)
    (hd : ∀ e ∈ inorder u, (e.date : ℤ) = colHeightBelow H e.key now) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = X ∧
      (rows.map (fun r => r.marks.card)).sum = splaySeqRotations X T + X.length ∧
      SearchCertificate H now (potential u) rows := by
  induction X generalizing T u now H with
  | nil => exact ⟨[], rfl, rfl, trivial⟩
  | cons x xs ih =>
      have hx : x ∈ elements T := hX x List.mem_cons_self
      have hordU : Ordered (u.map Entry.key) := he.symm ▸ ht
      have hmemU : x ∈ elements (u.map Entry.key) := he.symm ▸ hx
      obtain ⟨s, hl⟩ := Option.isSome_iff_exists.mp
        (locate_isSome_of_ordered_mem Entry.key hordU hmemU [])
      have old : s.before = u := locate_before Entry.key x [] u hl
      have nd : ((inorder s.before).map Entry.key).Nodup := by
        rw [← inorder_map, old, he]
        exact ht.nodup_inorder
      have pn := s.nodup_path Entry.key nd
      have card : (record s).marks.card = s.path.length := by
        rw [marks, List.toFinset_card_of_nodup pn, List.length_map]
      have hlocT : locate id x [] T = some (s.map Entry.key) := by
        have m := locate_map Entry.key x u []
        rw [List.map_nil, he, hl] at m
        exact m
      have hspec := locate_id_spec ht hx hlocT
      have next : (s.stampedAfter now).map Entry.key = (splay x T).tree := by
        rw [Spine.erase_stampedAfter]
        exact hspec.1
      obtain ⟨valid, older⟩ := s.valid_stampedAfter now (old ▸ hv) (old ▸ ho)
      have dates : ∀ e ∈ inorder (s.stampedAfter now), (e.date : ℤ) =
          colHeightBelow (addRow H (record s).marks now) e.key (now + 1 : ℕ) := by
        intro e hm
        obtain ⟨z, hz, zk, eq⟩ := s.survivor_date now nd hm
        rw [eq, colHeightBelow_add_visit hb, marks]
        simp only [List.mem_toFinset]
        split_ifs
        · rfl
        · rw [← zk]; exact hd z (old ▸ hz)
      have hxs' : ∀ y ∈ xs, y ∈ elements (splay x T).tree := fun y hy =>
        (elements_splay x T).symm ▸ hX y (List.mem_cons_of_mem x hy)
      obtain ⟨rows, req, sum, cert⟩ := ih (splay x T).tree (ordered_splay ht x)
        (closedInterval_of_elements_eq (elements_splay x T) hc) hxs'
        (s.stampedAfter now) (now + 1) (addRow H (record s).marks now)
        next valid older (addRow_historyBelow_succ hb) dates
      refine ⟨record s :: rows, ?_, ?_, ?_⟩
      · rw [List.map_cons, request, locate_focus _ _ _ _ hl, req]
      · have hlen : s.path.length = (splay x T).rotations + 1 := by
          simpa [Spine.path, Spine.map] using hspec.2.2.1
        simp only [List.map_cons, List.sum_cons, splaySeqRotations, splaySeq,
          List.length_cons] at sum ⊢
        omega
      · exact ⟨facts hordU (he.symm ▸ hc) hv hd hl, potential (s.stampedAfter now),
          old ▸ balance s now (old ▸ hv) pn, cert⟩

/-- Erasing entry stamps from `initial t` recovers `t`. -/
theorem initial_erase {α : Type*} (t : BinaryTree α) : (initial t).map Entry.key = t := by
  induction t with
  | nil => rfl
  | node a _ _ hl hr => exact congrArg₂ (BinaryTree.node a) hl hr

/-- Every entry in `initial t` has date `0`, matching `colHeightBelow ∅ _ 1`. -/
theorem initial_dates (t : BinaryTree (Fin n)) (e : Entry (Fin n)) (he : e ∈ inorder (initial t)) :
    (e.date : ℤ) = colHeightBelow (∅ : History n) e.key 1 := by
  have h := (valid_initial t).2 e he
  simp [colHeightBelow, colRowsBelow]
  omega

/-- Every splay sequence `X` on a full `Ordered` BST `t : BinaryTree (Fin n)`
realizes a `SearchCertificate` with mark sum `splaySeqRotations X t + X.length`. -/
theorem exists_certified_search_rows (t : BinaryTree (Fin n)) (ht : Ordered t)
    (hfull : elements t = Finset.univ) (X : List (Fin n)) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = X ∧
      (rows.map (fun r => r.marks.card)).sum = splaySeqRotations X t + X.length ∧
      SearchCertificate ∅ 1 0 rows := by
  obtain ⟨hv, ho⟩ := valid_initial t
  have hc : ClosedInterval t := fun _ _ _ _ y _ =>
    mem_inorder_iff_mem_elements.mpr (hfull ▸ Finset.mem_univ y)
  have h := certified_rows_of_steps markedSearchRow (fun _ => rfl) (fun _ => rfl)
    (fun hord hcl v d l => search_step_facts_of_closed hord hcl v d l)
    search_step_balance X t ht hc (fun x _ => hfull ▸ Finset.mem_univ x)
    (initial t) 1 ∅ (initial_erase t) hv ho (historyBelow_empty n 1) (initial_dates t)
  simpa only [potential_initial] using h

end Cslib.DataStructure.SplayTree.Stamped
