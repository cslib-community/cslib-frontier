/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Stock

/-!
# Hirsch construction: `Network`

Formalizes the `Network` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Network`, `first`, `refine`, `Process`, `mid`, `last`, and 6 further entries.

## Main results

* `finer`, `links`, `pair`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Network` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

open Classical in
/-- `Network` in the `Network` stage of [OpenAI2026Hirsch]. -/
structure Network (u : Dials) (I : Type*) where
  /-- Field `w` of `Network`. -/
  w : Board I (u.a ^ u.h)
  /-- Field `slot` of `Network`. -/
  slot : u.Ticket → I → I
  /-- Field `same` of `Network`. -/
  same : ∀ a i, w.layer (slot a i) = w.layer i
  /-- Field `jump` of `Network`. -/
  jump : ∀ a i, slot a i ≠ i → w.live i ∧ w.rank (slot a i) < w.rank i

namespace Network

variable {u : Dials} {I : Type*} (Q : Network u I)

open Classical in
/-- Definition `first` in the `Network` stage of [OpenAI2026Hirsch]. -/
def first : Q.w.Round where
  mark i _ := Q.w.Middle i ∧ Q.w.live i
  middle _ _ h := h
  jump _ _ _ := False
  localJump _ _ _ h := h.elim

open Classical in
/-- Definition `refine` in the `Network` stage of [OpenAI2026Hirsch]. -/
def refine (r : Q.w.Round) (a : u.Ticket) (P : I → Prop) : Q.w.Round where
  mark i e := r.mark i e ∧ (if e = u.side a then P (Q.w.step i e)
    else Q.w.live (Q.slot a i) ∧ P (Q.w.step (Q.slot a i) (u.side a)))
  middle i e h := r.middle i e h.1
  jump i e j := r.jump i e j ∨ e = !(u.side a) ∧ Q.slot a i = j ∧ j ≠ i
  localJump := by
    rintro i e j (h | ⟨_, rfl, hn⟩)
    · exact r.localJump _ _ _ h
    · exact ⟨(Q.jump a i hn).1, Q.same a i, (Q.jump a i hn).2⟩

open Classical in
/-- Theorem `finer` in the `Network` stage of [OpenAI2026Hirsch]. -/
theorem finer (r : Q.w.Round) (a : u.Ticket) (P : I → Prop) : (Q.refine r a P).Finer r :=
  ⟨fun _ _ h => h.1, fun _ _ _ h => .inl h⟩

open Classical in
/-- Theorem `links` in the `Network` stage of [OpenAI2026Hirsch]. -/
theorem links (r : Q.w.Round) (a : u.Ticket) (P : I → Prop) :
    (Q.refine r a P).Links (u.side a) P := by
  constructor
  · intro i h
    simpa [refine] using h.2
  intro i h
  have hh : Q.w.live (Q.slot a i) ∧ P (Q.w.step (Q.slot a i) (u.side a)) := by simpa using h.2
  have hmid := (r.middle _ _ h.1).1
  refine ⟨Q.slot a i, ?_, by simpa [Board.Middle, Q.same] using hmid, hh⟩
  by_cases he : Q.slot a i = i
  · exact .inl he
  · exact .inr (.inr ⟨rfl, rfl, he⟩)

variable [Fintype I] (v : u.Valid)

open Classical in
/-- `Process` in the `Network` stage of [OpenAI2026Hirsch]. -/
structure Process (k : ℕ) (c : u.History k) where
  /-- Field `raw` of `Process`. -/
  raw : (v.coin (I := I)).Raw I
  /-- Field `rule` of `Process`. -/
  rule : Coins.Rules raw
  /-- Field `round` of `Process`. -/
  round : Q.w.Round
  /-- Field `stage` of `Process`. -/
  stage : Board.Stage u.stamp u k rule round (u.east k c)

namespace Process

variable {Q v} {k : ℕ} {c : u.History k} (g : Q.Process v k c) (hk : k < u.h) (s : u.Scale)
  (b : u.Bin)

open Classical in
/-- Definition `mid` in the `Network` stage of [OpenAI2026Hirsch]. -/
def mid := Q.refine g.round (u.ticket hk c s none) (fun i => g.stage.scale v hk i = s)

open Classical in
/-- Definition `last` in the `Network` stage of [OpenAI2026Hirsch]. -/
def last :=
    Q.refine (g.mid hk s) (u.ticket hk c s (some b)) (fun i => g.stage.pick v hk (g.mid hk s) i = b)

open Classical in
/-- Definition `succ` in the `Network` stage of [OpenAI2026Hirsch]. -/
def succ : Q.Process v (k + 1) ((c, s), b) where
  raw := g.raw.join (v.fresh hk) ((v.fresh_tag hk).separate g.stage.view)
  rule := g.stage.advance v hk (v.foil hk g.stage.rate) (v.fresh_tag hk) (g.mid hk s)
  round := g.last hk s b
  stage := g.stage.next v hk _ _ rfl le_rfl (Q.finer ..) (Q.finer ..) (Q.links ..) (Q.links ..)

open Classical in
/-- Definition `checked` in the `Network` stage of [OpenAI2026Hirsch]. -/
def checked := Board.Stage.screened u k g.rule g.round (u.east k c)

end Process

open Classical in
/-- Definition `process` in the `Network` stage of [OpenAI2026Hirsch]. -/
def process : ∀ k, k ≤ u.h → (c : u.History k) → Q.Process v k c
  | 0, _, _ =>
    ⟨v.atom 0, Coins.Rules.initial _, Q.first, Board.Stage.initial v (v.tagged 0) rfl _ _⟩
  | k + 1, hk, ((prev, sc), b) => (process k (by omega) prev).succ (by omega) sc b

open Classical in
/-- Definition `want` in the `Network` stage of [OpenAI2026Hirsch]. -/
def want : u.Ticket → I → Prop
  | ⟨k, (prev, sc), none⟩, i =>
    let g := Q.process v k.val k.isLt.le prev
    g.stage.scale v k.isLt i = sc
  | ⟨k, (prev, sc), some b⟩, i =>
    let g := Q.process v k.val k.isLt.le prev
    g.stage.pick v k.isLt (g.mid k.isLt sc) i = b

open Classical in
/-- Definition `done` in the `Network` stage of [OpenAI2026Hirsch]. -/
def done (c : u.History u.h) := Q.process v u.h le_rfl c

open Classical in
/-- Definition `passes` in the `Network` stage of [OpenAI2026Hirsch]. -/
def passes (c : u.History u.h) (x : Table (u.Cell I)) (i : I) := i ∈ (Q.done v c).checked.pass x

open Classical in
/-- Theorem `pair` in the `Network` stage of [OpenAI2026Hirsch]. -/
theorem pair (c : u.History u.h) {i j : I} (hi : Q.w.place i = Q.w.place j) (hne : i ≠ j) :
    u.gamma * (u.rate u.h) ^ 2 ≤ v.coin.law.prob (fun x => Q.passes v c x i ∧ Q.passes v c x j) :=
      by
  let g := Q.done v c
  have card : ({i, j} : Finset I).card = 2 := by simp [hne]
  have hh := (g.stage.checked v).passage (s := {i, j}) (card.le.trans v.keys) (by
    intro k hk
    left
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [hi]) (v.reliable _ le_rfl)
  change u.gamma * g.raw.rate ^ ({i, j} : Finset I).card ≤ _ at hh
  rw [g.stage.rate, card] at hh
  exact hh.trans (v.coin.law.mono fun _ h => ⟨h (by simp), h (by simp)⟩)

end Network
end Cslib.Polyhedra.Hirsch.Layer.Board
