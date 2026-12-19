/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Board
import CslibFrontier.Tactic.FinsetCard

/-!
# Hirsch construction: `Redirect`

Formalizes the `Redirect` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `tests`, `Finer`.

## Main results

* `Trip.split`, `Trip.step`, `Trip.redirect`, `Trip.carry`, `transfers`, `Trip.bound`, and 4
  further entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Redirect` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board.Round

variable {I : Type*} {n : ℕ} {w : Board I n}
  {r q : w.Round} {area : Set ℕ} {i j k g : I} {a b c : Budget} {path pre rest : List I}

open Classical in
/-- Theorem `Trip.split` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem Trip.split (h : r.Trip area i j b path) (he : path = pre ++ g :: rest) :
    ∃ u d a, r.Trip area i u a pre ∧ w.place u ∈ area ∧ r.mark u d ∧
      w.step u d = g ∧ a + atLayer (w.layer u) ≤ b := by
  induction h generalizing pre with
  | nil => simp at he
  | @go i j k d b a path hi hm ha ht ih =>
    have more : ∀ l, path = l ++ g :: rest → pre = r.charge i d ++ l →
        ∃ u e f, r.Trip area i u f pre ∧ w.place u ∈ area ∧ r.mark u e ∧
          w.step u e = g ∧ f + atLayer (w.layer u) ≤ b := by
      intro l he' he''
      obtain ⟨u, e, f, hf, hu, hg, hkey, hb⟩ := ih he'
      rw [he'']
      exact ⟨u, e, _,.go hi hm le_rfl hf, hu, hg, hkey, by
        rw [add_assoc]
        exact (add_le_add_right hb _).trans ha⟩
    by_cases hc : r.mark i d
    swap
    · exact more pre (by simpa [charge, hc] using he) (by simp [charge, hc])
    cases pre with
    | nil =>
      have hg : w.step i d = g := (List.cons.inj (by simpa only [charge, ite_eq_left hc,
        List.singleton_append, List.nil_append] using he)).1
      exact ⟨i, d, 0,.nil, hi, hc, hg, by simpa using (le_self_add.trans ha)⟩
    | cons x l =>
      simp only [charge, ite_eq_left hc, List.cons_append, List.nil_append, List.cons.injEq] at he
      exact more l he.2 (by simp [charge, hc, he.1])

open Classical in
/-- Theorem `Trip.step` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem Trip.step (hi : w.place i ∈ area) {d : Bool} (hm : r.Move i d j) :
    r.Trip area i j (atLayer (w.layer i)) (r.charge i d) := by
  simpa using Trip.go hi hm (le_refl (atLayer (w.layer i) + 0)) (.nil (b := 0))

open Classical in
/-- Theorem `Trip.redirect` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem Trip.redirect (h : r.Trip area i j b (pre ++ g :: rest)) :
    r.Trip area i g b (pre ++ [g]) := by
  obtain ⟨u, d, a, hp, hu, hc, rfl, hb⟩ := h.split rfl
  simpa [charge, hc] using (hp.append (.step hu (r.basic (r.middle _ _ hc).2 d))).more hb

open Classical in
/-- Theorem `Trip.carry` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem Trip.carry {d : Bool} {s : Finset I} (h : r.Trip area i j a path)
    (hn : ¬Trial.Hit s path) (hc : (r.test area d c i).Covers s) (hb : a + b ≤ c) :
    (r.test area d b j).Covers s := by
  rintro l ⟨v, hv, ht⟩
  obtain ⟨g, hg, hs⟩ := hc _ ⟨v, hv, (h.append ht).more hb⟩
  exact ⟨g, (List.mem_append.mp hg).resolve_left (fun hh => hn ⟨g, hh, hs⟩), hs⟩

open Classical in
/-- Theorem `transfers` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem transfers (d : Bool) (hb : a + b ≤ c) :
    (r.paths area a i).Transfers (r.test area d c i) (r.test area d b) := by
  rintro pre g rest ⟨j, hp⟩ s hc hn hg
  apply hp.redirect.carry _ hc hb
  rintro ⟨v, hv, hs⟩
  rcases List.mem_append.mp hv with hh | hh
  · exact hn ⟨v, hh, hs⟩
  · exact hg (List.mem_singleton.mp hh ▸ hs)

open Classical in
/-- Theorem `Trip.bound` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem Trip.bound (h : r.Trip area i j b path) (x : ℕ) :
    (Trial.keysAt w.place path {x}).card ≤ b (3 * x + 1) := by
  induction h with
  | nil => simp [Trial.keysAt]
  | @go i j k d b a path hi hm ha ht ih =>
    have hh := ha (3 * x + 1)
    simp only [Pi.add_apply] at hh
    by_cases hc : r.mark i d
    swap
    · simpa [charge, hc] using ih.trans (Nat.le_add_left .. |>.trans hh)
    have mid := (r.middle _ _ hc).1
    have eq := (w.middle_step mid hm.1 d).2
    by_cases hx : w.place i = x
    · have he : 3 * x + 1 = w.layer i := by unfold Middle at mid; unfold place at hx; omega
      simp only [atLayer, ite_eq_left he] at hh
      have sub : Trial.keysAt w.place (r.charge i d ++ path) {x} ⊆
          insert (w.step i d) (Trial.keysAt w.place path {x}) := by
        intro v hv
        simp [charge, hc] at hv ⊢
        tauto
      finset_card
    · have he : Trial.keysAt w.place (r.charge i d ++ path) {x} =
          Trial.keysAt w.place path {x} := by
        ext v
        simp [charge, hc]
        grind
      rw [he]
      omega

open Classical in
/-- Definition `tests` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
def tests (r : w.Round) (area : Set ℕ) (dir : Bool) (i : I) (a b : Budget) (e d : ℕ)
    (he : a ≤ flat e) (hb : a + flat d ≤ b) : Trial.Tests w.place e d where
  short := r.test area dir a i
  long := r.test area dir b i
  next := r.test area dir (flat d)
  refines := test_mono _ _ _ _ (le_self_add.trans hb)
  transfer := fun pre g rest ⟨j, _, ht⟩ => transfers dir hb pre g rest ⟨j, ht⟩
  shortBound := fun _ ⟨_, _, ht⟩ x => (ht.bound x).trans (he _)
  nextBound := fun _ _ ⟨_, _, ht⟩ x => ht.bound x

open Classical in
/-- `Finer` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
structure Finer (q r : w.Round) : Prop where
  /-- Field `marks` of `Finer`. -/
  marks : ∀ i d, q.mark i d → r.mark i d
  /-- Field `jumps` of `Finer`. -/
  jumps : ∀ i d j, r.jump i d j → q.jump i d j

open Classical in
/-- Theorem `Finer.refl` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem Finer.refl (r : w.Round) : r.Finer r := ⟨fun _ _ h => h, fun _ _ _ h => h⟩

open Classical in
/-- Theorem `Finer.trans` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem Finer.trans {u : w.Round} (h : u.Finer q) (h' : q.Finer r) : u.Finer r :=
  ⟨fun i d hi => h'.marks i d (h.marks i d hi), fun i d j hj => h.jumps i d j (h'.jumps i d j hj)⟩

open Classical in
/-- Theorem `Finer.trip` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem Finer.trip (h : q.Finer r) (ht : r.Trip area i j b path) :
    ∃ l, q.Trip area i j b l ∧ l ⊆ path := by
  induction ht with
  | nil => exact ⟨[],.nil, fun _ hh => hh⟩
  | go hi hm ha ht ih =>
    obtain ⟨l, hl, hs⟩ := ih
    refine ⟨_,.go hi ⟨hm.1, hm.2.imp_right (h.jumps _ _ _)⟩ ha hl, ?_⟩
    intro v hv
    rcases List.mem_append.mp hv with hh | hh
    · obtain ⟨hc, he⟩ := q.charge_mem.mp hh
      exact List.mem_append_left _ (r.charge_mem.mpr ⟨h.marks _ _ hc, he⟩)
    · exact List.mem_append_right _ (hs hh)

open Classical in
/-- Theorem `Finer.test` in the `Redirect` stage of [OpenAI2026Hirsch]. -/
theorem Finer.test (h : q.Finer r) {d : Bool} (hb : a ≤ b) :
    (r.test area d a i).Refines (q.test area d b i) := by
  rintro s hc path ⟨j, hj, ht⟩
  obtain ⟨l, hl, hs⟩ := h.trip ht
  obtain ⟨g, hg, hm⟩ := hc _ ⟨j, hj, hl.more hb⟩
  exact ⟨g, hs hg, hm⟩

end Cslib.Polyhedra.Hirsch.Layer.Board.Round
