/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Basic
public import CslibFrontier.Computability.Pebbling.Path
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Tactic.FinsetCard

/-!
# The black-white pebble game

The black-white pebble game on a directed graph `G` (introduced by Cook and Sethi [CookSethi1976])
extends the black pebble game of `CslibFrontier.Computability.Pebbling.Basic` with nondeterministic
white pebbles. A configuration `C : Cslib.Pebbling.BWConfig V` consists of a finite set `C.black`
of black pebbles and a finite set `C.white` of white pebbles, using `C.card = C.black.card +
C.white.card` pebbles in total.

Following Nordström's convention without sliding ([Nordstrom2013], Definition 2.10;
[Nordstrom2015Survey], Section 2, Definition 2.1 and Proposition 2.5), a legal move either:

1. places a black pebble on `v` when every immediate predecessor of `v` carries a pebble
   (`u ∈ C.black ∪ C.white`);
2. removes a black pebble from `v` unconditionally;
3. places a white pebble on `v` unconditionally; or
4. removes a white pebble from `v` when every immediate predecessor of `v` carries a pebble.

Because white pebbles may be placed freely, a complete pebbling must also discharge all white
pebbles. Following `CslibFrontier.Computability.Pebbling.Reversible`, we formalize both standard
end conditions:

* **Visiting** (`Cslib.Pebbling.BlackWhitePebblable`, `Cslib.Pebbling.blackWhitePebblingPrice`):
  a run from the empty configuration back to the empty configuration that visits a configuration
  pebbling `v` ([Nordstrom2015Survey]).
* **Persistent** (`Cslib.Pebbling.PersistentBlackWhitePebblable`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice`): a run from the empty configuration ending
  with a single black pebble on `v` and no white pebbles ([CookSethi1976]; [Klawe1985]).

On every loopless graph the two prices satisfy `blackWhitePebblingPrice G v ≤
persistentBlackWhitePebblingPrice G v ≤ blackWhitePebblingPrice G v + 1` (and both are attained;
for instance on `completeBinaryTree 2` and `pyramid 2` the prices are `3` and `4`).

## Main definitions

* `Cslib.Pebbling.BWConfig`: configurations `(black, white)` with `card` and `pebbles`.
* `Cslib.Pebbling.BWMove`, `Cslib.Pebbling.BWMove.dual`, `Cslib.Pebbling.BWMove.map`: moves of the
  black-white pebble game, time-reversal dual moves, and vertex renaming.
* `Cslib.Pebbling.BlackWhiteStep`: one legal move without a pebble budget.
* `Cslib.Pebbling.blackWhitePebbleGame G s`: the game with `s` pebbles as a cslib `LTS`.
* `Cslib.Pebbling.BlackWhitePebblable G s v`, `Cslib.Pebbling.blackWhitePebblingPrice G v`:
  visiting complete black-white pebblability and its minimum budget.
* `Cslib.Pebbling.PersistentBlackWhitePebblable G s v`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice G v`: persistent black-white pebblability and
  its minimum budget.

## Main results

* `Cslib.Pebbling.exists_blackWhitePebbleGame_mTr_reverse`: time-reversal duality swapping black
  and white pebbles on any loopless graph.
* `Cslib.Pebbling.exists_blackWhitePebbleGame_mTr_union`: keeping a frozen configuration `F` costs
  at most `F.card` extra pebbles.
* `Cslib.Pebbling.BlackWhiteStep.filter`, `Cslib.Pebbling.exists_blackWhitePebbleGame_mTr_filter`:
  restricting runs to predecessor-closed vertex sets.
* `Cslib.Pebbling.persistentBlackWhitePebblingPrice_le_blackPebblingPrice`,
  `Cslib.Pebbling.blackWhitePebblingPrice_le_persistentBlackWhitePebblingPrice`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_le_blackWhitePebblingPrice_add_one`: general
  price comparisons.
* `Cslib.Pebbling.blackWhitePebblable_of_two_pred_persistent`,
  `Cslib.Pebbling.persistentBlackWhitePebblable_of_two_pred`,
  `Cslib.Pebbling.persistentBlackWhitePebblable_of_four_grandpred`,
  `Cslib.Pebbling.persistentBlackWhitePebblable_of_graded_two_pred`,
  `Cslib.Pebbling.blackWhitePebblable_of_graded_two_pred`: generic fan-in-2 composition steps and
  graded upper bounds (`V(k + 1) ≤ max(P(k), 3)`, `P(k + 1) ≤ max(P(k) + 1, 3)`, and
  `P(k + 2) ≤ max(P(k) + 1, 4)`).
* `Cslib.Pebbling.blackWhitePebblingPrice_relIso`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_relIso`: graph isomorphism invariance.
* `Cslib.Pebbling.blackWhitePebblingPrice_pathDigraph_succ`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_pathDigraph_succ`: exact prices on
  `pathDigraph`.

## References

* [S. A. Cook and R. Sethi, *Storage requirements for deterministic polynomial time recognizable
  languages*][CookSethi1976] (background provenance for the black-white pebble game; internal
  theorem/page locators not asserted here).
* [F. Meyer auf der Heide, *A comparison of two variations of a pebble game on
  graphs*][MeyerAufDerHeide1981] (background provenance for factor-2 black-white speedup on trees;
  internal locators not asserted here).
* [M. M. Klawe, *A tight bound for black and white pebbles on the pyramid*][Klawe1985] (background
  provenance for persistent pyramid bounds; see `BlackWhitePyramid.lean`).
* [J. Nordström, *Pebble games, proof complexity, and time-space trade-offs*][Nordstrom2013],
  Definition 2.10.
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Section 2 (Definition 2.1,
  Definition 2.4, and Proposition 2.5; 25 March 2015 manuscript).
-/

public section

namespace Cslib.Pebbling

/-! ## Configurations and moves -/

/-- A configuration of the black-white pebble game: finite sets of black- and white-pebbled
vertices. -/
@[ext]
structure BWConfig (V : Type*) where
  /-- Vertices carrying black pebbles. -/
  black : Finset V
  /-- Vertices carrying white pebbles. -/
  white : Finset V

namespace BWConfig

variable {V W : Type*}

/-- The empty configuration, with no pebbles of either color. -/
@[expose] def empty : BWConfig V := ⟨∅, ∅⟩

/-- Total number of pebbles on the graph. -/
@[expose] def card (C : BWConfig V) : ℕ := C.black.card + C.white.card

/-- All vertices carrying at least one pebble (black or white). -/
@[expose] def pebbles [DecidableEq V] (C : BWConfig V) : Finset V := C.black ∪ C.white

/-- Swap black and white pebbles (time-reversal duality). -/
@[expose] def swap (C : BWConfig V) : BWConfig V := ⟨C.white, C.black⟩

/-- Transport a configuration along a vertex embedding. -/
@[expose] def map (f : V ↪ W) (C : BWConfig V) : BWConfig W := ⟨C.black.map f, C.white.map f⟩

/-- Restrict a configuration to vertices satisfying `p`. -/
@[expose] def filter (p : V → Prop) [DecidablePred p] (C : BWConfig V) : BWConfig V :=
  ⟨C.black.filter p, C.white.filter p⟩

/-- Componentwise union of two configurations. -/
@[expose] def union [DecidableEq V] (C D : BWConfig V) : BWConfig V :=
  ⟨C.black ∪ D.black, C.white ∪ D.white⟩

@[simp] theorem empty_black : (empty : BWConfig V).black = ∅ := rfl
@[simp] theorem empty_white : (empty : BWConfig V).white = ∅ := rfl
@[simp] theorem card_empty : (empty : BWConfig V).card = 0 := by simp [card]
@[simp] theorem pebbles_empty [DecidableEq V] : (empty : BWConfig V).pebbles = ∅ := by
  simp [pebbles]
@[simp] theorem swap_empty : (empty : BWConfig V).swap = empty := rfl
@[simp] theorem swap_swap (C : BWConfig V) : C.swap.swap = C := rfl
@[simp] theorem card_swap (C : BWConfig V) : C.swap.card = C.card := Nat.add_comm _ _
@[simp] theorem pebbles_swap [DecidableEq V] (C : BWConfig V) : C.swap.pebbles = C.pebbles :=
  Finset.union_comm _ _
@[simp] theorem map_empty (f : V ↪ W) : (empty : BWConfig V).map f = empty := by
  ext <;> simp [map]
@[simp] theorem card_map (f : V ↪ W) (C : BWConfig V) : (C.map f).card = C.card := by
  simp [card, map]
@[simp] theorem filter_empty (p : V → Prop) [DecidablePred p] :
    (empty : BWConfig V).filter p = empty := by
  ext <;> simp [filter]
theorem card_filter_le (p : V → Prop) [DecidablePred p] (C : BWConfig V) :
    (C.filter p).card ≤ C.card :=
  Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
theorem card_pebbles_le [DecidableEq V] (C : BWConfig V) : C.pebbles.card ≤ C.card :=
  Finset.card_union_le _ _
theorem card_union_le [DecidableEq V] (C D : BWConfig V) :
    (C.union D).card ≤ C.card + D.card := by
  simp only [card, union]
  finset_card

end BWConfig

/-- A move of the black-white pebble game. -/
inductive BWMove (V : Type*) where
  | placeBlack (v : V)
  | removeBlack (v : V)
  | placeWhite (v : V)
  | removeWhite (v : V)

namespace BWMove

variable {V W : Type*}

/-- The time-reversed dual move, exchanging black and white pebbles. -/
@[expose] def dual : BWMove V → BWMove V
  | .placeBlack v => .removeWhite v
  | .removeBlack v => .placeWhite v
  | .placeWhite v => .removeBlack v
  | .removeWhite v => .placeBlack v

@[simp] theorem dual_dual (m : BWMove V) : m.dual.dual = m := by
  cases m <;> rfl

/-- Rename the vertex of a move. -/
@[expose] def map (f : V → W) : BWMove V → BWMove W
  | .placeBlack v => .placeBlack (f v)
  | .removeBlack v => .removeBlack (f v)
  | .placeWhite v => .placeWhite (f v)
  | .removeWhite v => .removeWhite (f v)

end BWMove

/-! ## The game -/

section Game

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- One legal move of the black-white pebble game (without sliding), with no pebble budget. -/
inductive BlackWhiteStep : BWConfig V → BWMove V → BWConfig V → Prop where
  | placeBlack {C : BWConfig V} {v : V} (h : ∀ u, G.Adj u v → u ∈ C.pebbles) :
      BlackWhiteStep C (.placeBlack v) ⟨insert v C.black, C.white⟩
  | removeBlack {C : BWConfig V} {v : V} :
      BlackWhiteStep C (.removeBlack v) ⟨C.black.erase v, C.white⟩
  | placeWhite {C : BWConfig V} {v : V} :
      BlackWhiteStep C (.placeWhite v) ⟨C.black, insert v C.white⟩
  | removeWhite {C : BWConfig V} {v : V} (h : ∀ u, G.Adj u v → u ∈ C.pebbles) :
      BlackWhiteStep C (.removeWhite v) ⟨C.black, C.white.erase v⟩

/-- The black-white pebble game with `s` pebbles. -/
@[expose] def blackWhitePebbleGame (s : ℕ) : LTS (BWConfig V) (BWMove V) where
  Tr C m D := BlackWhiteStep G C m D ∧ D.card ≤ s

/-- `v` can be black-white pebbled with at most `s` pebbles (visiting convention): some run from
the empty configuration back to the empty configuration visits a configuration pebbling `v`. -/
@[expose] def BlackWhitePebblable (s : ℕ) (v : V) : Prop :=
  ∃ (ms₁ ms₂ : List (BWMove V)) (C : BWConfig V),
    (blackWhitePebbleGame G s).MTr .empty ms₁ C ∧ v ∈ C.pebbles ∧
      (blackWhitePebbleGame G s).MTr C ms₂ .empty

/-- `v` can be persistently black-white pebbled with at most `s` pebbles: some run from the empty
configuration ends with a single black pebble on `v` and no white pebbles. -/
@[expose] def PersistentBlackWhitePebblable (s : ℕ) (v : V) : Prop :=
  ∃ ms : List (BWMove V), (blackWhitePebbleGame G s).MTr .empty ms ⟨{v}, ∅⟩

/-- The (visiting) black-white pebbling price of `v`: the least `s` in `ℕ∞` such that `v` is
black-white pebblable with `s` pebbles, and `⊤` when no budget suffices. -/
noncomputable def blackWhitePebblingPrice (v : V) : ℕ∞ :=
  ⨅ s : {s : ℕ // BlackWhitePebblable G s v}, (s.val : ℕ∞)

/-- The persistent black-white pebbling price of `v`: the least `s` in `ℕ∞` such that `v` is
persistently black-white pebblable with `s` pebbles, and `⊤` when no budget suffices. -/
noncomputable def persistentBlackWhitePebblingPrice (v : V) : ℕ∞ :=
  ⨅ s : {s : ℕ // PersistentBlackWhitePebblable G s v}, (s.val : ℕ∞)

end Game

/-! ## Core API, duality, union, and filtering -/

section API

variable {V : Type*} [DecidableEq V] {G : Digraph V}

theorem blackWhitePebbleGame_tr {s : ℕ} {C D : BWConfig V} {m : BWMove V} :
    (blackWhitePebbleGame G s).Tr C m D ↔ BlackWhiteStep G C m D ∧ D.card ≤ s := Iff.rfl

theorem blackWhitePebbleGame_mTr_mono {s t : ℕ} (hst : s ≤ t) {C D : BWConfig V}
    {ms : List (BWMove V)} (h : (blackWhitePebbleGame G s).MTr C ms D) :
    (blackWhitePebbleGame G t).MTr C ms D := by
  induction h with
  | refl => exact .refl
  | stepL h _ ih => exact .stepL ⟨h.1, h.2.trans hst⟩ ih

theorem card_le_of_blackWhitePebbleGame_mTr {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (h : (blackWhitePebbleGame G s).MTr C ms D) (hC : C.card ≤ s) : D.card ≤ s := by
  induction h with
  | refl => exact hC
  | stepL h _ ih => exact ih h.2

theorem BlackWhitePebblable.mono {s t : ℕ} (hst : s ≤ t) {v : V}
    (h : BlackWhitePebblable G s v) : BlackWhitePebblable G t v := by
  obtain ⟨ms₁, ms₂, C, h₁, hv, h₂⟩ := h
  exact ⟨ms₁, ms₂, C, blackWhitePebbleGame_mTr_mono hst h₁, hv,
    blackWhitePebbleGame_mTr_mono hst h₂⟩

theorem PersistentBlackWhitePebblable.mono {s t : ℕ} (hst : s ≤ t) {v : V}
    (h : PersistentBlackWhitePebblable G s v) : PersistentBlackWhitePebblable G t v := by
  obtain ⟨ms, hms⟩ := h
  exact ⟨ms, blackWhitePebbleGame_mTr_mono hst hms⟩

theorem BlackWhitePebblable.one_le {s : ℕ} {v : V} (h : BlackWhitePebblable G s v) : 1 ≤ s := by
  obtain ⟨_, _, C, h₁, hv, _⟩ := h
  have hpos : 1 ≤ C.pebbles.card := Finset.card_pos.2 ⟨v, hv⟩
  exact hpos.trans (C.card_pebbles_le.trans (card_le_of_blackWhitePebbleGame_mTr h₁ (by simp)))

theorem PersistentBlackWhitePebblable.one_le {s : ℕ} {v : V}
    (h : PersistentBlackWhitePebblable G s v) : 1 ≤ s := by
  obtain ⟨_, hms⟩ := h
  simpa [BWConfig.card] using card_le_of_blackWhitePebbleGame_mTr hms (by simp)

/-- On a loopless graph, a single black-white step reversed with colors swapped is either a no-op
or a single legal step. -/
theorem BlackWhiteStep.reverse (hG : ∀ v, ¬ G.Adj v v) {C D : BWConfig V} {m : BWMove V}
    (h : BlackWhiteStep G C m D) :
    D.swap = C.swap ∨ BlackWhiteStep G D.swap m.dual C.swap := by
  cases h with
  | @placeBlack v hpred =>
    by_cases hv : v ∈ C.black
    · left; ext <;> simp [BWConfig.swap, Finset.insert_eq_of_mem hv]
    · right
      have heq : (⟨C.white, (insert v C.black).erase v⟩ : BWConfig V) = C.swap := by
        ext <;> simp [BWConfig.swap, Finset.erase_insert hv]
      rw [← heq]
      refine .removeWhite fun u hu => ?_
      have hmem := hpred u hu
      simp only [BWConfig.pebbles, BWConfig.swap, Finset.mem_union, Finset.mem_insert] at hmem ⊢
      tauto
  | @removeBlack v =>
    by_cases hv : v ∈ C.black
    · right
      have heq : (⟨C.white, insert v (C.black.erase v)⟩ : BWConfig V) = C.swap := by
        ext <;> simp [BWConfig.swap, Finset.insert_erase hv]
      rw [← heq]
      exact .placeWhite
    · left; ext <;> simp [BWConfig.swap, Finset.erase_eq_of_notMem hv]
  | @placeWhite v =>
    by_cases hv : v ∈ C.white
    · left; ext <;> simp [BWConfig.swap, Finset.insert_eq_of_mem hv]
    · right
      have heq : (⟨(insert v C.white).erase v, C.black⟩ : BWConfig V) = C.swap := by
        ext <;> simp [BWConfig.swap, Finset.erase_insert hv]
      rw [← heq]
      exact .removeBlack
  | @removeWhite v hpred =>
    by_cases hv : v ∈ C.white
    · right
      have heq : (⟨insert v (C.white.erase v), C.black⟩ : BWConfig V) = C.swap := by
        ext <;> simp [BWConfig.swap, Finset.insert_erase hv]
      rw [← heq]
      refine .placeBlack fun u hu => ?_
      have hne : u ≠ v := fun huv => hG u (huv ▸ hu)
      have hmem := hpred u hu
      simp only [BWConfig.pebbles, BWConfig.swap, Finset.mem_union, Finset.mem_erase] at hmem ⊢
      tauto
    · left; ext <;> simp [BWConfig.swap, Finset.erase_eq_of_notMem hv]

/-- **Time-reversal duality.** On a loopless graph, any black-white run played backwards with
black and white pebbles swapped is a valid run with the same budget. -/
theorem exists_blackWhitePebbleGame_mTr_reverse (hG : ∀ v, ¬ G.Adj v v) {s : ℕ}
    {C D : BWConfig V} {ms : List (BWMove V)} (h : (blackWhitePebbleGame G s).MTr C ms D)
    (hC : C.card ≤ s) :
    ∃ ms', (blackWhitePebbleGame G s).MTr D.swap ms' C.swap := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    obtain ⟨ms', ih⟩ := ih htr.2
    rcases htr.1.reverse hG with heq | hstep
    · exact ⟨ms', heq ▸ ih⟩
    · exact ⟨ms' ++ [m.dual], LTS.MTr.stepR _ ih ⟨hstep, by simpa using hC⟩⟩

/-- On a loopless graph, persistently black-pebbling `v` with `s` pebbles is equivalent to
clearing a single white pebble on `v` with `s` pebbles. -/
theorem persistentBlackWhitePebblable_iff_clear_white (hG : ∀ v, ¬ G.Adj v v) {s : ℕ} {v : V}
    (hs : 1 ≤ s) :
    PersistentBlackWhitePebblable G s v ↔
      ∃ ms, (blackWhitePebbleGame G s).MTr ⟨∅, {v}⟩ ms .empty := by
  constructor
  · rintro ⟨ms, hms⟩
    have hrev := exists_blackWhitePebbleGame_mTr_reverse hG hms (by simp)
    simpa [BWConfig.swap, BWConfig.empty] using hrev
  · rintro ⟨ms, hms⟩
    have hrev := exists_blackWhitePebbleGame_mTr_reverse hG hms (by simpa [BWConfig.card] using hs)
    simpa [BWConfig.swap, BWConfig.empty, PersistentBlackWhitePebblable] using hrev

/-- Keeping a frozen configuration `F` in place throughout a black-white run costs at most
`F.card` extra pebbles. -/
theorem exists_blackWhitePebbleGame_mTr_union {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (h : (blackWhitePebbleGame G s).MTr C ms D) (F : BWConfig V) :
    ∃ ms', (blackWhitePebbleGame G (s + F.card)).MTr (C.union F) ms' (D.union F) := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    obtain ⟨ms', ih⟩ := ih
    have hcard' : (C₂.union F).card ≤ s + F.card :=
      (C₂.card_union_le F).trans (Nat.add_le_add_right htr.2 _)
    cases htr.1 with
    | @placeBlack v hv =>
      have heq : (⟨insert v (C₁.black ∪ F.black), C₁.white ∪ F.white⟩ : BWConfig V) =
          (⟨insert v C₁.black, C₁.white⟩ : BWConfig V).union F := by
        ext <;> simp [BWConfig.union, Finset.insert_union]
      refine ⟨.placeBlack v :: ms', .stepL ⟨heq ▸ .placeBlack fun u hu => ?_, hcard'⟩ ih⟩
      have hmem := hv u hu
      simp only [BWConfig.pebbles, BWConfig.union, Finset.mem_union] at hmem ⊢
      tauto
    | @removeBlack v =>
      by_cases hvF : v ∈ F.black
      · have heq : (⟨C₁.black.erase v, C₁.white⟩ : BWConfig V).union F = C₁.union F := by
          ext <;> simp [BWConfig.union, Finset.erase_union_of_mem hvF]
        exact ⟨ms', heq ▸ ih⟩
      · have heq : (⟨(C₁.black ∪ F.black).erase v, C₁.white ∪ F.white⟩ : BWConfig V) =
            (⟨C₁.black.erase v, C₁.white⟩ : BWConfig V).union F := by
          ext <;> simp [BWConfig.union, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvF]
        exact ⟨.removeBlack v :: ms', .stepL ⟨heq ▸ .removeBlack, hcard'⟩ ih⟩
    | @placeWhite v =>
      have heq : (⟨C₁.black ∪ F.black, insert v (C₁.white ∪ F.white)⟩ : BWConfig V) =
          (⟨C₁.black, insert v C₁.white⟩ : BWConfig V).union F := by
        ext <;> simp [BWConfig.union, Finset.insert_union]
      exact ⟨.placeWhite v :: ms', .stepL ⟨heq ▸ .placeWhite, hcard'⟩ ih⟩
    | @removeWhite v hv =>
      by_cases hvF : v ∈ F.white
      · have heq : (⟨C₁.black, C₁.white.erase v⟩ : BWConfig V).union F = C₁.union F := by
          ext <;> simp [BWConfig.union, Finset.erase_union_of_mem hvF]
        exact ⟨ms', heq ▸ ih⟩
      · have heq : (⟨C₁.black ∪ F.black, (C₁.white ∪ F.white).erase v⟩ : BWConfig V) =
            (⟨C₁.black, C₁.white.erase v⟩ : BWConfig V).union F := by
          ext <;> simp [BWConfig.union, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvF]
        refine ⟨.removeWhite v :: ms', .stepL ⟨heq ▸ .removeWhite fun u hu => ?_, hcard'⟩ ih⟩
        have hmem := hv u hu
        simp only [BWConfig.pebbles, BWConfig.union, Finset.mem_union] at hmem ⊢
        tauto

private theorem exists_mTr_hold_black {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (h : (blackWhitePebbleGame G s).MTr C ms D) (v : V) :
    ∃ ms', (blackWhitePebbleGame G (s + 1)).MTr ⟨insert v C.black, C.white⟩ ms'
      ⟨insert v D.black, D.white⟩ := by
  have hms' := exists_blackWhitePebbleGame_mTr_union h ⟨{v}, ∅⟩
  have heq (E : BWConfig V) : E.union ⟨{v}, ∅⟩ = ⟨insert v E.black, E.white⟩ := by
    ext <;> simp [BWConfig.union]
  have hcard : (⟨{v}, ∅⟩ : BWConfig V).card = 1 := by simp [BWConfig.card]
  rwa [heq C, heq D, hcard] at hms'

/-- Restricting a black-white step to a predecessor-closed set gives a step or no change. -/
theorem BlackWhiteStep.filter {p : V → Prop} [DecidablePred p]
    (hp : ∀ u v, G.Adj u v → p v → p u) {C D : BWConfig V} {m : BWMove V}
    (h : BlackWhiteStep G C m D) :
    D.filter p = C.filter p ∨ BlackWhiteStep G (C.filter p) m (D.filter p) := by
  have hpred_p {v : V} (hpv : p v) (hpred : ∀ u, G.Adj u v → u ∈ C.pebbles) :
      ∀ u, G.Adj u v → u ∈ (C.filter p).pebbles := fun u hu => by
    simpa only [BWConfig.pebbles, BWConfig.filter, Finset.mem_union, Finset.mem_filter,
      hp u v hu hpv, and_true] using hpred u hu
  have herase_not {v : V} (hpv : ¬ p v) (S : Finset V) : (S.erase v).filter p = S.filter p := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem fun hm => hpv (Finset.mem_filter.1 hm).2]
  cases h with
  | @placeBlack v hpred =>
    by_cases hpv : p v
    · have heq : (⟨insert v C.black, C.white⟩ : BWConfig V).filter p =
          ⟨insert v (C.black.filter p), C.white.filter p⟩ := by
        ext <;> simp [BWConfig.filter, Finset.filter_insert, hpv]
      exact .inr (heq ▸ .placeBlack (hpred_p hpv hpred))
    · left; ext <;> simp [BWConfig.filter, Finset.filter_insert, hpv]
  | @removeBlack v =>
    by_cases hpv : p v
    · have heq : (⟨C.black.erase v, C.white⟩ : BWConfig V).filter p =
          ⟨(C.black.filter p).erase v, C.white.filter p⟩ := by
        ext <;> simp [BWConfig.filter, Finset.filter_erase]
      exact .inr (heq ▸ .removeBlack)
    · exact .inl (BWConfig.ext (herase_not hpv _) rfl)
  | @placeWhite v =>
    by_cases hpv : p v
    · have heq : (⟨C.black, insert v C.white⟩ : BWConfig V).filter p =
          ⟨C.black.filter p, insert v (C.white.filter p)⟩ := by
        ext <;> simp [BWConfig.filter, Finset.filter_insert, hpv]
      exact .inr (heq ▸ .placeWhite)
    · left; ext <;> simp [BWConfig.filter, Finset.filter_insert, hpv]
  | @removeWhite v hpred =>
    by_cases hpv : p v
    · have heq : (⟨C.black, C.white.erase v⟩ : BWConfig V).filter p =
          ⟨C.black.filter p, (C.white.filter p).erase v⟩ := by
        ext <;> simp [BWConfig.filter, Finset.filter_erase]
      exact .inr (heq ▸ .removeWhite (hpred_p hpv hpred))
    · exact .inl (BWConfig.ext rfl (herase_not hpv _))

/-- Restricting a black-white run to a predecessor-closed set preserves the budget. -/
theorem exists_blackWhitePebbleGame_mTr_filter {p : V → Prop} [DecidablePred p]
    (hp : ∀ u v, G.Adj u v → p v → p u) {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (h : (blackWhitePebbleGame G s).MTr C ms D) :
    ∃ ms', (blackWhitePebbleGame G s).MTr (C.filter p) ms' (D.filter p) := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    obtain ⟨ms', ih⟩ := ih
    rcases htr.1.filter hp with heq | hstep
    · exact ⟨ms', heq ▸ ih⟩
    · exact ⟨m :: ms', .stepL ⟨hstep, (C₂.card_filter_le p).trans htr.2⟩ ih⟩

/-! ## Price API and comparisons -/

theorem blackWhitePebblingPrice_le {s : ℕ} {v : V} (h : BlackWhitePebblable G s v) :
    blackWhitePebblingPrice G v ≤ s :=
  ENat.iInf_subtype_natCast_le (d := fun s => s) h

theorem blackWhitePebblingPrice_eq_top_iff {v : V} :
    blackWhitePebblingPrice G v = ⊤ ↔ ∀ s, ¬ BlackWhitePebblable G s v := by
  rw [← not_iff_not]
  simpa only [blackWhitePebblingPrice, not_forall, not_not] using
    (ENat.iInf_subtype_natCast_ne_top_iff (P := fun s => BlackWhitePebblable G s v)
      (d := fun s => s))

theorem blackWhitePebblable_blackWhitePebblingPrice {v : V}
    (h : blackWhitePebblingPrice G v ≠ ⊤) :
    BlackWhitePebblable G (blackWhitePebblingPrice G v).toNat v := by
  obtain ⟨s, hs, hmin⟩ := ENat.exists_eq_iInf_subtype_natCast (d := fun s => s)
    ((ENat.iInf_subtype_natCast_ne_top_iff (d := fun s => s)).1 h)
  change (s : ℕ∞) = blackWhitePebblingPrice G v at hmin
  rwa [← hmin, ENat.toNat_natCast]

theorem blackWhitePebblingPrice_eq {n : ℕ} {v : V} (h : BlackWhitePebblable G n v)
    (hle : ∀ s, BlackWhitePebblable G s v → n ≤ s) : blackWhitePebblingPrice G v = n :=
  le_antisymm (blackWhitePebblingPrice_le h)
    ((ENat.le_iInf_subtype_natCast_iff (d := fun s => s)).2 fun _ hs =>
      ENat.natCast_le_natCast.2 (hle _ hs))

theorem persistentBlackWhitePebblingPrice_le {s : ℕ} {v : V}
    (h : PersistentBlackWhitePebblable G s v) : persistentBlackWhitePebblingPrice G v ≤ s :=
  ENat.iInf_subtype_natCast_le (d := fun s => s) h

theorem persistentBlackWhitePebblingPrice_eq_top_iff {v : V} :
    persistentBlackWhitePebblingPrice G v = ⊤ ↔ ∀ s, ¬ PersistentBlackWhitePebblable G s v := by
  rw [← not_iff_not]
  simpa only [persistentBlackWhitePebblingPrice, not_forall, not_not] using
    (ENat.iInf_subtype_natCast_ne_top_iff (P := fun s => PersistentBlackWhitePebblable G s v)
      (d := fun s => s))

theorem persistentBlackWhitePebblable_persistentBlackWhitePebblingPrice {v : V}
    (h : persistentBlackWhitePebblingPrice G v ≠ ⊤) :
    PersistentBlackWhitePebblable G (persistentBlackWhitePebblingPrice G v).toNat v := by
  obtain ⟨s, hs, hmin⟩ := ENat.exists_eq_iInf_subtype_natCast (d := fun s => s)
    ((ENat.iInf_subtype_natCast_ne_top_iff (d := fun s => s)).1 h)
  change (s : ℕ∞) = persistentBlackWhitePebblingPrice G v at hmin
  rwa [← hmin, ENat.toNat_natCast]

theorem persistentBlackWhitePebblingPrice_eq {n : ℕ} {v : V}
    (h : PersistentBlackWhitePebblable G n v)
    (hle : ∀ s, PersistentBlackWhitePebblable G s v → n ≤ s) :
    persistentBlackWhitePebblingPrice G v = n :=
  le_antisymm (persistentBlackWhitePebblingPrice_le h)
    ((ENat.le_iInf_subtype_natCast_iff (d := fun s => s)).2 fun _ hs =>
      ENat.natCast_le_natCast.2 (hle _ hs))

/-- Every persistent black-white pebbling yields a visiting complete black-white pebbling with
the same budget (by removing the final black pebble). -/
theorem PersistentBlackWhitePebblable.blackWhitePebblable {s : ℕ} {v : V}
    (h : PersistentBlackWhitePebblable G s v) : BlackWhitePebblable G s v := by
  obtain ⟨ms, hms⟩ := h
  refine ⟨ms, [.removeBlack v], ⟨{v}, ∅⟩, hms, by simp [BWConfig.pebbles], ?_⟩
  have heq : (⟨({v} : Finset V).erase v, ∅⟩ : BWConfig V) = .empty := by ext <;> simp
  exact .stepL ⟨heq ▸ .removeBlack, by simp⟩ .refl

/-- Visiting black-white pebbling never costs more than persistent black-white pebbling. -/
theorem blackWhitePebblingPrice_le_persistentBlackWhitePebblingPrice {v : V} :
    blackWhitePebblingPrice G v ≤ persistentBlackWhitePebblingPrice G v :=
  ENat.iInf_subtype_natCast_mono (d := fun s => s) fun _ =>
    PersistentBlackWhitePebblable.blackWhitePebblable

/-- On a loopless graph, every visiting black-white run can be oriented so that `v` carries a
black pebble at the visit. -/
theorem blackWhitePebblable_iff_exists_black (hG : ∀ v, ¬ G.Adj v v) {s : ℕ} {v : V} :
    BlackWhitePebblable G s v ↔
      ∃ (ms₁ ms₂ : List (BWMove V)) (C : BWConfig V),
        (blackWhitePebbleGame G s).MTr .empty ms₁ C ∧ v ∈ C.black ∧
          (blackWhitePebbleGame G s).MTr C ms₂ .empty := by
  constructor
  · rintro ⟨ms₁, ms₂, C, h₁, hv, h₂⟩
    rcases Finset.mem_union.1 hv with hvb | hvw
    · exact ⟨ms₁, ms₂, C, h₁, hvb, h₂⟩
    · obtain ⟨ms₂', h₂'⟩ := exists_blackWhitePebbleGame_mTr_reverse hG h₂
        (card_le_of_blackWhitePebbleGame_mTr h₁ (by simp))
      obtain ⟨ms₁', h₁'⟩ := exists_blackWhitePebbleGame_mTr_reverse hG h₁ (by simp)
      exact ⟨ms₂', ms₁', C.swap, h₂', hvw, h₁'⟩
  · rintro ⟨ms₁, ms₂, C, h₁, hvb, h₂⟩
    exact ⟨ms₁, ms₂, C, h₁, Finset.mem_union_left _ hvb, h₂⟩

/-- On a loopless graph, holding a black pebble on `v` during the cleanup phase converts any
visiting black-white pebbling of budget `s` into a persistent one of budget `s + 1`. -/
theorem BlackWhitePebblable.persistentBlackWhitePebblable_succ (hG : ∀ v, ¬ G.Adj v v)
    {s : ℕ} {v : V} (h : BlackWhitePebblable G s v) :
    PersistentBlackWhitePebblable G (s + 1) v := by
  obtain ⟨ms₁, ms₂, C, h₁, hvb, h₂⟩ := (blackWhitePebblable_iff_exists_black hG).1 h
  obtain ⟨ms₂', h₂'⟩ := exists_mTr_hold_black h₂ v
  rw [Finset.insert_eq_of_mem hvb, BWConfig.empty_black, BWConfig.empty_white,
    insert_empty_eq] at h₂'
  exact ⟨ms₁ ++ ms₂', LTS.MTr.comp _ (blackWhitePebbleGame_mTr_mono (Nat.le_succ s) h₁) h₂'⟩

/-- Persistent black-white pebbling costs at most one pebble more than visiting pebbling. -/
theorem persistentBlackWhitePebblingPrice_le_blackWhitePebblingPrice_add_one
    (hG : ∀ v, ¬ G.Adj v v) {v : V} :
    persistentBlackWhitePebblingPrice G v ≤ blackWhitePebblingPrice G v + 1 := by
  by_cases h : blackWhitePebblingPrice G v = ⊤
  · rw [h, top_add]
    exact le_top
  · calc
      persistentBlackWhitePebblingPrice G v ≤
          ((blackWhitePebblingPrice G v).toNat + 1 : ℕ) :=
        persistentBlackWhitePebblingPrice_le
          ((blackWhitePebblable_blackWhitePebblingPrice h).persistentBlackWhitePebblable_succ hG)
      _ = blackWhitePebblingPrice G v + 1 := by
        rw [Nat.cast_add, ENat.natCast_toNat h, Nat.cast_one]

/-- Every black pebbling run embeds into the black-white pebble game with the same budget. -/
theorem blackWhitePebbleGame_mTr_of_blackPebbleGame_mTr {s : ℕ} {C D : Finset V}
    {ms : List (Move V)} (h : (blackPebbleGame G s).MTr C ms D) :
    ∃ ms', (blackWhitePebbleGame G s).MTr ⟨C, ∅⟩ ms' ⟨D, ∅⟩ := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    obtain ⟨ms', ih⟩ := ih
    cases htr.1 with
    | @place v hv =>
      refine ⟨.placeBlack v :: ms', .stepL ⟨.placeBlack fun u hu => ?_, ?_⟩ ih⟩
      · exact Finset.mem_union_left _ (hv u hu)
      · simpa [BWConfig.card] using htr.2
    | @remove v =>
      exact ⟨.removeBlack v :: ms', .stepL ⟨.removeBlack, by simpa [BWConfig.card] using htr.2⟩ ih⟩

/-- Every black pebbling is a persistent black-white pebbling with the same budget. -/
theorem BlackPebblable.persistentBlackWhitePebblable {s : ℕ} {v : V} (h : BlackPebblable G s v) :
    PersistentBlackWhitePebblable G s v := by
  obtain ⟨ms, hms⟩ := blackPebblable_iff_exists_mTr_singleton.1 h
  exact blackWhitePebbleGame_mTr_of_blackPebbleGame_mTr hms

/-- Persistent black-white pebbling never costs more than black pebbling. -/
theorem persistentBlackWhitePebblingPrice_le_blackPebblingPrice {v : V} :
    persistentBlackWhitePebblingPrice G v ≤ blackPebblingPrice G v :=
  le_blackPebblingPrice_iff.2 fun _ h =>
    persistentBlackWhitePebblingPrice_le h.persistentBlackWhitePebblable

/-- Visiting black-white pebbling never costs more than black pebbling. -/
theorem blackWhitePebblingPrice_le_blackPebblingPrice {v : V} :
    blackWhitePebblingPrice G v ≤ blackPebblingPrice G v :=
  blackWhitePebblingPrice_le_persistentBlackWhitePebblingPrice.trans
    persistentBlackWhitePebblingPrice_le_blackPebblingPrice

/-! ## Sources and basic lower bounds -/

/-- A source is persistently black-white pebblable with one pebble. -/
theorem persistentBlackWhitePebblable_one_of_source {v : V} (hv : ∀ u, ¬ G.Adj u v) :
    PersistentBlackWhitePebblable G 1 v :=
  (blackPebblable_one_of_source hv).persistentBlackWhitePebblable

/-- A source has persistent black-white pebbling price `1`. -/
theorem persistentBlackWhitePebblingPrice_eq_one_of_source {v : V} (hv : ∀ u, ¬ G.Adj u v) :
    persistentBlackWhitePebblingPrice G v = 1 :=
  persistentBlackWhitePebblingPrice_eq (persistentBlackWhitePebblable_one_of_source hv)
    fun _ h => h.one_le

/-- A source has visiting black-white pebbling price `1`. -/
theorem blackWhitePebblingPrice_eq_one_of_source {v : V} (hv : ∀ u, ¬ G.Adj u v) :
    blackWhitePebblingPrice G v = 1 :=
  blackWhitePebblingPrice_eq (persistentBlackWhitePebblable_one_of_source hv).blackWhitePebblable
    fun _ h => h.one_le

/-- If `v` enters `black` during a run from `C` to `D`, then at the placement step every
predecessor of `v` carries a pebble simultaneously with `v` (on a loopless graph). -/
theorem exists_placeBlack_of_mTr {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (h : (blackWhitePebbleGame G s).MTr C ms D) {v : V} (hvC : v ∉ C.black) (hvD : v ∈ D.black) :
    ∃ E : BWConfig V, E.card ≤ s ∧ v ∈ E.black ∧ ∀ u, G.Adj u v → u ∈ E.pebbles := by
  induction h with
  | refl => exact absurd hvD hvC
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    by_cases hv₂ : v ∈ C₂.black
    · cases htr.1 with
      | @placeBlack w hw =>
        rcases Finset.mem_insert.1 hv₂ with rfl | hmem
        · refine ⟨⟨insert v C₁.black, C₁.white⟩, htr.2, Finset.mem_insert_self v _, fun u hu => ?_⟩
          rcases Finset.mem_union.1 (hw u hu) with hub | huw
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hub)
          · exact Finset.mem_union_right _ huw
        · exact absurd hmem hvC
      | removeBlack => exact absurd (Finset.mem_of_mem_erase hv₂) hvC
      | placeWhite => exact absurd hv₂ hvC
      | removeWhite => exact absurd hv₂ hvC
    · exact ih hv₂ hvD

private theorem card_succ_le_of_blackWhitePebblable (hG : ∀ w, ¬ G.Adj w w) {s : ℕ} {v : V}
    (S : Finset V) (hS : ∀ u ∈ S, G.Adj u v) (h : BlackWhitePebblable G s v) :
    S.card + 1 ≤ s := by
  obtain ⟨ms₁, _, C, h₁, hvb, _⟩ := (blackWhitePebblable_iff_exists_black hG).1 h
  obtain ⟨E, hEs, hvE, hpred⟩ := exists_placeBlack_of_mTr h₁ (Finset.notMem_empty v) hvb
  have hvS : v ∉ S := fun hv => hG v (hS v hv)
  have hsub : insert v S ⊆ E.pebbles :=
    Finset.insert_subset (Finset.mem_union_left _ hvE) fun u hu => hpred u (hS u hu)
  exact (Finset.card_insert_of_notMem hvS).symm.le.trans
    ((Finset.card_le_card hsub).trans (E.card_pebbles_le.trans hEs))

/-- A vertex with a predecessor needs at least two pebbles in any visiting black-white run
(on a loopless graph). -/
theorem BlackWhitePebblable.two_le_of_adj (hG : ∀ w, ¬ G.Adj w w) {s : ℕ} {u v : V}
    (huv : G.Adj u v) (h : BlackWhitePebblable G s v) : 2 ≤ s := by
  simpa using card_succ_le_of_blackWhitePebblable hG {u} (by simp [huv]) h

/-- A vertex with two distinct predecessors needs at least three pebbles in any visiting
black-white run (on a loopless graph, without sliding). -/
theorem BlackWhitePebblable.three_le_of_two_adj (hG : ∀ w, ¬ G.Adj w w) {s : ℕ} {y z v : V}
    (hy : G.Adj y v) (hz : G.Adj z v) (hyz : y ≠ z) (h : BlackWhitePebblable G s v) : 3 ≤ s := by
  simpa [Finset.card_pair hyz] using
    card_succ_le_of_blackWhitePebblable hG {y, z} (by simp [hy, hz]) h

/-! ## Generic fan-in-2 upper-bound compositions -/

/-- Visiting composition for fan-in 2 (`V(k + 1) ≤ max(P(k), 3)`): persistently pebble `y`, guess
`z` with a white pebble, black-pebble `v`, drop `y` and `v`, and clear `z` by time reversal. -/
theorem blackWhitePebblable_of_two_pred_persistent (hG : ∀ w, ¬ G.Adj w w) {s : ℕ} {v y z : V}
    (hpred : ∀ u, G.Adj u v → u = y ∨ u = z)
    (hy : PersistentBlackWhitePebblable G s y) (hz : PersistentBlackWhitePebblable G s z)
    (hs : 3 ≤ s) : BlackWhitePebblable G s v := by
  obtain ⟨msy, hmsy⟩ := hy
  obtain ⟨msz, hmsz⟩ := (persistentBlackWhitePebblable_iff_clear_white hG (by omega)).1 hz
  have h1 : (blackWhitePebbleGame G s).Tr ⟨{y}, ∅⟩ (.placeWhite z) ⟨{y}, {z}⟩ :=
    ⟨by simpa using BlackWhiteStep.placeWhite (G := G) (C := ⟨{y}, ∅⟩) (v := z),
      by simp [BWConfig.card]; omega⟩
  have h2 : (blackWhitePebbleGame G s).Tr ⟨{y}, {z}⟩ (.placeBlack v) ⟨insert v {y}, {z}⟩ := by
    refine ⟨.placeBlack fun u hu => ?_, ?_⟩
    · rcases hpred u hu with rfl | rfl <;> simp [BWConfig.pebbles]
    · simp only [BWConfig.card]; finset_card
  have h3 : (blackWhitePebbleGame G s).Tr ⟨insert v {y}, {z}⟩ (.removeBlack v)
      ⟨(insert v ({y} : Finset V)).erase v, {z}⟩ :=
    ⟨.removeBlack, by simp only [BWConfig.card]; finset_card⟩
  have h4 : (blackWhitePebbleGame G s).Tr ⟨(insert v ({y} : Finset V)).erase v, {z}⟩
      (.removeBlack y) ⟨∅, {z}⟩ :=
    ⟨(show ((insert v ({y} : Finset V)).erase v).erase y = ∅ by ext; simp; tauto) ▸ .removeBlack,
      by simp [BWConfig.card]; omega⟩
  exact ⟨msy ++ [.placeWhite z, .placeBlack v], .removeBlack v :: .removeBlack y :: msz,
    ⟨insert v {y}, {z}⟩, LTS.MTr.comp _ hmsy (.stepL h1 (.stepL h2 .refl)),
    by simp [BWConfig.pebbles], .stepL h3 (.stepL h4 hmsz)⟩

/-- Persistent composition for fan-in 2 (`P(k + 1) ≤ max(P(k) + 1, 3)`): persistently pebble `y`,
guess `z` with a white pebble, black-pebble `v`, drop `y`, and clear `z` while holding `v`. -/
theorem persistentBlackWhitePebblable_of_two_pred (hG : ∀ w, ¬ G.Adj w w) {s : ℕ} {v y z : V}
    (hyv : y ≠ v) (hpred : ∀ u, G.Adj u v → u = y ∨ u = z)
    (hy : PersistentBlackWhitePebblable G s y) (hz : PersistentBlackWhitePebblable G s z)
    (hs : 2 ≤ s) : PersistentBlackWhitePebblable G (s + 1) v := by
  obtain ⟨msy, hmsy⟩ := hy
  obtain ⟨msz, hmsz⟩ := (persistentBlackWhitePebblable_iff_clear_white hG (by omega)).1 hz
  obtain ⟨msz', hmsz'⟩ := exists_mTr_hold_black hmsz v
  simp only [BWConfig.empty_black, BWConfig.empty_white, insert_empty_eq] at hmsz'
  have h1 : (blackWhitePebbleGame G (s + 1)).Tr ⟨{y}, ∅⟩ (.placeWhite z) ⟨{y}, {z}⟩ :=
    ⟨by simpa using BlackWhiteStep.placeWhite (G := G) (C := ⟨{y}, ∅⟩) (v := z),
      by simp [BWConfig.card]; omega⟩
  have h2 : (blackWhitePebbleGame G (s + 1)).Tr ⟨{y}, {z}⟩ (.placeBlack v)
      ⟨insert v {y}, {z}⟩ := by
    refine ⟨.placeBlack fun u hu => ?_, ?_⟩
    · rcases hpred u hu with rfl | rfl <;> simp [BWConfig.pebbles]
    · have := Finset.card_insert_le v ({y} : Finset V)
      simp only [BWConfig.card, Finset.card_singleton] at this ⊢; omega
  have h3 : (blackWhitePebbleGame G (s + 1)).Tr ⟨insert v {y}, {z}⟩ (.removeBlack y)
      ⟨{v}, {z}⟩ :=
    ⟨(show (insert v ({y} : Finset V)).erase y = {v} by ext; simp; grind) ▸ .removeBlack,
      by simp [BWConfig.card]; omega⟩
  exact ⟨_, LTS.MTr.comp _ (blackWhitePebbleGame_mTr_mono (Nat.le_succ s) hmsy)
      (.stepL h1 (.stepL h2 (.stepL h3 hmsz')))⟩

/-- Two-level persistent composition for fan-in 2 (`P(k + 2) ≤ P(k) + 1` for `P(k) ≥ 3`),
underlying the factor-2 black-white pebbling speedup on complete binary trees [MeyerAufDerHeide1981]
and pyramids [Klawe1985]. Notice that `y₂` and `z₁` need not be distinct, so this lemma applies
uniformly to both trees and pyramids. -/
theorem persistentBlackWhitePebblable_of_four_grandpred (hG : ∀ w, ¬ G.Adj w w) {s : ℕ}
    {v y z y₁ y₂ z₁ z₂ : V}
    (hv : ∀ u, G.Adj u v → u = y ∨ u = z)
    (hy : ∀ u, G.Adj u y → u = y₁ ∨ u = y₂)
    (hz : ∀ u, G.Adj u z → u = z₁ ∨ u = z₂)
    (hy₁y : y₁ ≠ y) (hyv : y ≠ v) (hyz₁ : y ≠ z₁) (hz₂z : z₂ ≠ z) (hz₁v : z₁ ≠ v)
    (hpy₁ : PersistentBlackWhitePebblable G s y₁)
    (hpy₂ : PersistentBlackWhitePebblable G s y₂)
    (hpz₁ : PersistentBlackWhitePebblable G s z₁)
    (hpz₂ : PersistentBlackWhitePebblable G s z₂)
    (hs : 3 ≤ s) : PersistentBlackWhitePebblable G (s + 1) v := by
  -- Phase 1–3: persistently pebble `y` in budget `s + 1`.
  obtain ⟨ms_y, hms_y⟩ :=
    persistentBlackWhitePebblable_of_two_pred hG hy₁y hy hpy₁ hpy₂ (by omega)
  -- Phase 4: pebble `z₁` while keeping `y` black → `({y, z₁}, ∅)`.
  obtain ⟨ms_z₁, hms_z₁⟩ := hpz₁
  obtain ⟨ms_z₁', hms_z₁'⟩ := exists_mTr_hold_black hms_z₁ y
  simp only [BWConfig.empty_black, BWConfig.empty_white, insert_empty_eq] at hms_z₁'
  -- Phase 5: 6 moves from `({y, z₁}, ∅)` to `({v}, {z₂})` using at most 4 ≤ s + 1 pebbles.
  have h5a : (blackWhitePebbleGame G (s + 1)).Tr ⟨{y, z₁}, ∅⟩ (.placeWhite z) ⟨{y, z₁}, {z}⟩ :=
    ⟨by simpa using BlackWhiteStep.placeWhite (G := G) (C := ⟨{y, z₁}, ∅⟩) (v := z), by
      have := Finset.card_le_two (a := y) (b := z₁)
      simp only [BWConfig.card, Finset.card_singleton]; omega⟩
  have h5b : (blackWhitePebbleGame G (s + 1)).Tr ⟨{y, z₁}, {z}⟩ (.placeBlack v)
      ⟨insert v {y, z₁}, {z}⟩ := by
    refine ⟨.placeBlack fun u hu => ?_, ?_⟩
    · rcases hv u hu with rfl | rfl <;> simp [BWConfig.pebbles]
    · have h1 := Finset.card_insert_le v ({y, z₁} : Finset V)
      have h2 := Finset.card_le_two (a := y) (b := z₁)
      simp only [BWConfig.card, Finset.card_singleton] at h1 h2 ⊢; omega
  have h5c : (blackWhitePebbleGame G (s + 1)).Tr ⟨insert v {y, z₁}, {z}⟩ (.removeBlack y)
      ⟨{v, z₁}, {z}⟩ :=
    ⟨(show (insert v ({y, z₁} : Finset V)).erase y = {v, z₁} by ext; simp; grind) ▸ .removeBlack, by
      have := Finset.card_le_two (a := v) (b := z₁)
      simp only [BWConfig.card, Finset.card_singleton]; omega⟩
  have h5d : (blackWhitePebbleGame G (s + 1)).Tr ⟨{v, z₁}, {z}⟩ (.placeWhite z₂)
      ⟨{v, z₁}, {z₂, z}⟩ :=
    ⟨by simpa using BlackWhiteStep.placeWhite (G := G) (C := ⟨{v, z₁}, {z}⟩) (v := z₂), by
      have := Finset.card_le_two (a := v) (b := z₁)
      have := Finset.card_le_two (a := z₂) (b := z)
      simp only [BWConfig.card]; omega⟩
  have h5e : (blackWhitePebbleGame G (s + 1)).Tr ⟨{v, z₁}, {z₂, z}⟩ (.removeWhite z)
      ⟨{v, z₁}, {z₂}⟩ := by
    refine ⟨(show ({z₂, z} : Finset V).erase z = {z₂} by ext; simp; grind) ▸ .removeWhite ?_, ?_⟩
    · intro u hu; rcases hz u hu with rfl | rfl <;> simp [BWConfig.pebbles]
    · have := Finset.card_le_two (a := v) (b := z₁)
      simp only [BWConfig.card, Finset.card_singleton]; omega
  have h5f : (blackWhitePebbleGame G (s + 1)).Tr ⟨{v, z₁}, {z₂}⟩ (.removeBlack z₁)
      ⟨{v}, {z₂}⟩ :=
    ⟨(show ({v, z₁} : Finset V).erase z₁ = {v} by ext; simp; grind) ▸ .removeBlack,
      by simp [BWConfig.card]; omega⟩
  -- Phase 6: clear `z₂` while keeping `v` black → `({v}, ∅)`.
  obtain ⟨ms_z₂, hms_z₂⟩ := (persistentBlackWhitePebblable_iff_clear_white hG (by omega)).1 hpz₂
  obtain ⟨ms_z₂', hms_z₂'⟩ := exists_mTr_hold_black hms_z₂ v
  simp only [BWConfig.empty_black, BWConfig.empty_white, insert_empty_eq] at hms_z₂'
  exact ⟨_, LTS.MTr.comp _ hms_y (LTS.MTr.comp _ hms_z₁'
    (.stepL h5a (.stepL h5b (.stepL h5c (.stepL h5d (.stepL h5e (.stepL h5f hms_z₂')))))))⟩

omit [DecidableEq V] in
private theorem graded_irrefl (lvl : V → ℕ) (h0 : ∀ v, lvl v = 0 → ∀ u, ¬ G.Adj u v)
    (hsucc : ∀ v k, lvl v = k + 1 →
      ∃ y z, lvl y = k ∧ lvl z = k ∧ ∀ u, G.Adj u v → u = y ∨ u = z) :
    ∀ w, ¬ G.Adj w w := fun w hww => by
  rcases Nat.eq_zero_or_pos (lvl w) with hw0 | hpos
  · exact h0 w hw0 w hww
  · obtain ⟨y, z, hy, hz, hpred⟩ := hsucc w (lvl w - 1) (by omega)
    rcases hpred w hww with rfl | rfl <;> omega

/-- On a graded fan-in-2 digraph (sources at grade `0`, and each vertex of grade `k + 1` having two
grade-`k` vertices covering its predecessors, so lower grades are nonempty), every vertex `v` of
grade `lvl v ≥ 1` is persistently black-white pebblable with `lvl v / 2 + 3` pebbles. -/
theorem persistentBlackWhitePebblable_of_graded_two_pred (lvl : V → ℕ)
    (h0 : ∀ v, lvl v = 0 → ∀ u, ¬ G.Adj u v)
    (hsucc : ∀ v k, lvl v = k + 1 →
      ∃ y z, lvl y = k ∧ lvl z = k ∧ ∀ u, G.Adj u v → u = y ∨ u = z)
    {v : V} (hv : lvl v ≠ 0) :
    PersistentBlackWhitePebblable G (lvl v / 2 + 3) v := by
  have hG := graded_irrefl (G := G) lvl h0 hsucc
  have hne_lvl {a b : V} (hl : lvl a ≠ lvl b) : a ≠ b := fun e => hl (congrArg lvl e)
  suffices ∀ k (u : V), lvl u = k → k ≠ 0 → PersistentBlackWhitePebblable G (k / 2 + 3) u from
    this (lvl v) v rfl hv
  intro k
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro u hu hk
  match k, hu with
  | 0, _ => exact absurd rfl hk
  | 1, hu =>
    obtain ⟨y, z, hy0, hz0, hpred⟩ := hsucc u 0 hu
    have hyz := Finset.card_le_two (a := y) (b := z)
    exact (BlackPebblable.of_forall_adj {y, z}
      (fun w hw => by rcases hpred w hw with rfl | rfl <;> simp)
      ((Finset.forall_mem_insert _ _ _).2 ⟨blackPebblable_one_of_source (h0 y hy0),
        fun _ hw => Finset.mem_singleton.1 hw ▸ blackPebblable_one_of_source (h0 z hz0)⟩)
      (by omega) (by omega)).persistentBlackWhitePebblable
  | 2, hu =>
    obtain ⟨y, z, hy1, hz1, hpred⟩ := hsucc u 1 hu
    exact persistentBlackWhitePebblable_of_two_pred hG (hne_lvl (by omega)) hpred
      (ih 1 (by omega) y hy1 (by omega)) (ih 1 (by omega) z hz1 (by omega)) (by omega)
  | m + 3, hu =>
    obtain ⟨y, z, hy, hz, hpred_u⟩ := hsucc u (m + 2) hu
    obtain ⟨y₁, y₂, hy₁, hy₂, hpred_y⟩ := hsucc y (m + 1) hy
    obtain ⟨z₁, z₂, hz₁, hz₂, hpred_z⟩ := hsucc z (m + 1) hz
    have hres := persistentBlackWhitePebblable_of_four_grandpred hG hpred_u hpred_y hpred_z
      (hne_lvl (by omega)) (hne_lvl (by omega)) (hne_lvl (by omega)) (hne_lvl (by omega))
      (hne_lvl (by omega))
      (ih (m + 1) (by omega) y₁ hy₁ (by omega)) (ih (m + 1) (by omega) y₂ hy₂ (by omega))
      (ih (m + 1) (by omega) z₁ hz₁ (by omega)) (ih (m + 1) (by omega) z₂ hz₂ (by omega))
      (by omega)
    rwa [show (m + 1) / 2 + 3 + 1 = (m + 3) / 2 + 3 by omega] at hres

/-- Visiting counterpart of `persistentBlackWhitePebblable_of_graded_two_pred`: every vertex `v` of
grade `lvl v ≥ 1` is black-white pebblable with `(lvl v + 1) / 2 + 2` pebbles. -/
theorem blackWhitePebblable_of_graded_two_pred (lvl : V → ℕ)
    (h0 : ∀ v, lvl v = 0 → ∀ u, ¬ G.Adj u v)
    (hsucc : ∀ v k, lvl v = k + 1 →
      ∃ y z, lvl y = k ∧ lvl z = k ∧ ∀ u, G.Adj u v → u = y ∨ u = z)
    {v : V} (hv : lvl v ≠ 0) :
    BlackWhitePebblable G ((lvl v + 1) / 2 + 2) v := by
  by_cases h1 : lvl v = 1
  · rw [show (lvl v + 1) / 2 + 2 = lvl v / 2 + 3 by omega]
    exact (persistentBlackWhitePebblable_of_graded_two_pred lvl h0 hsucc hv).blackWhitePebblable
  · obtain ⟨y, z, hy, hz, hpred⟩ := hsucc v (lvl v - 1) (by omega)
    have hpy := persistentBlackWhitePebblable_of_graded_two_pred lvl h0 hsucc (v := y) (by omega)
    have hpz := persistentBlackWhitePebblable_of_graded_two_pred lvl h0 hsucc (v := z) (by omega)
    have hres := blackWhitePebblable_of_two_pred_persistent (graded_irrefl lvl h0 hsucc) hpred hpy
      (by rwa [hz, ← hy] at hpz) (by omega)
    rwa [show lvl y / 2 + 3 = (lvl v + 1) / 2 + 2 by omega] at hres

end API

/-! ## Transport along graph isomorphisms -/

section Map

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {G : Digraph V} {H : Digraph W}

theorem BlackWhiteStep.map_relIso (e : G.Adj ≃r H.Adj) {C D : BWConfig V} {m : BWMove V}
    (h : BlackWhiteStep G C m D) :
    BlackWhiteStep H (C.map e.toEquiv.toEmbedding) (m.map e) (D.map e.toEquiv.toEmbedding) := by
  cases h with
  | @placeBlack v hv =>
    have heq : (⟨insert (e v) (C.black.map e.toEquiv.toEmbedding),
        C.white.map e.toEquiv.toEmbedding⟩ : BWConfig W) =
        (⟨insert v C.black, C.white⟩ : BWConfig V).map e.toEquiv.toEmbedding := by
      ext <;> simp [BWConfig.map]
    rw [← heq]
    refine .placeBlack fun u hu => ?_
    rw [← e.apply_symm_apply u] at hu ⊢
    rcases Finset.mem_union.1 (hv _ (e.map_rel_iff.1 hu)) with hmem | hmem
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hmem)
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hmem)
  | @removeBlack v =>
    have heq : (⟨(C.black.map e.toEquiv.toEmbedding).erase (e v),
        C.white.map e.toEquiv.toEmbedding⟩ : BWConfig W) =
        (⟨C.black.erase v, C.white⟩ : BWConfig V).map e.toEquiv.toEmbedding := by
      ext <;> simp [BWConfig.map]
    rw [← heq]
    exact .removeBlack
  | @placeWhite v =>
    have heq : (⟨C.black.map e.toEquiv.toEmbedding,
        insert (e v) (C.white.map e.toEquiv.toEmbedding)⟩ : BWConfig W) =
        (⟨C.black, insert v C.white⟩ : BWConfig V).map e.toEquiv.toEmbedding := by
      ext <;> simp [BWConfig.map]
    rw [← heq]
    exact .placeWhite
  | @removeWhite v hv =>
    have heq : (⟨C.black.map e.toEquiv.toEmbedding,
        (C.white.map e.toEquiv.toEmbedding).erase (e v)⟩ : BWConfig W) =
        (⟨C.black, C.white.erase v⟩ : BWConfig V).map e.toEquiv.toEmbedding := by
      ext <;> simp [BWConfig.map]
    rw [← heq]
    refine .removeWhite fun u hu => ?_
    rw [← e.apply_symm_apply u] at hu ⊢
    rcases Finset.mem_union.1 (hv _ (e.map_rel_iff.1 hu)) with hmem | hmem
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hmem)
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hmem)

theorem blackWhitePebbleGame_mTr_map_relIso (e : G.Adj ≃r H.Adj) {s : ℕ} {C D : BWConfig V}
    {ms : List (BWMove V)} (h : (blackWhitePebbleGame G s).MTr C ms D) :
    (blackWhitePebbleGame H s).MTr (C.map e.toEquiv.toEmbedding) (ms.map (BWMove.map e))
      (D.map e.toEquiv.toEmbedding) := by
  induction h with
  | refl => exact .refl
  | stepL h _ ih => exact .stepL ⟨h.1.map_relIso e, by simpa using h.2⟩ ih

private theorem BlackWhitePebblable.map_relIso (e : G.Adj ≃r H.Adj) {s : ℕ} {v : V}
    (h : BlackWhitePebblable G s v) : BlackWhitePebblable H s (e v) := by
  obtain ⟨ms₁, ms₂, C, h₁, hv, h₂⟩ := h
  refine ⟨ms₁.map (BWMove.map e), ms₂.map (BWMove.map e), C.map e.toEquiv.toEmbedding,
    by simpa using blackWhitePebbleGame_mTr_map_relIso e h₁, ?_,
    by simpa using blackWhitePebbleGame_mTr_map_relIso e h₂⟩
  rcases Finset.mem_union.1 hv with hmem | hmem
  · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hmem)
  · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hmem)

theorem blackWhitePebblable_relIso_iff (e : G.Adj ≃r H.Adj) {s : ℕ} {v : V} :
    BlackWhitePebblable H s (e v) ↔ BlackWhitePebblable G s v :=
  ⟨fun h => e.symm_apply_apply v ▸ h.map_relIso e.symm, fun h => h.map_relIso e⟩

private theorem PersistentBlackWhitePebblable.map_relIso (e : G.Adj ≃r H.Adj) {s : ℕ} {v : V}
    (h : PersistentBlackWhitePebblable G s v) : PersistentBlackWhitePebblable H s (e v) := by
  obtain ⟨ms, hms⟩ := h
  refine ⟨ms.map (BWMove.map e), ?_⟩
  have hsing : (⟨{v}, ∅⟩ : BWConfig V).map e.toEquiv.toEmbedding = ⟨{e v}, ∅⟩ := by
    ext <;> simp [BWConfig.map]
  simpa [hsing] using blackWhitePebbleGame_mTr_map_relIso e hms

theorem persistentBlackWhitePebblable_relIso_iff (e : G.Adj ≃r H.Adj) {s : ℕ} {v : V} :
    PersistentBlackWhitePebblable H s (e v) ↔ PersistentBlackWhitePebblable G s v :=
  ⟨fun h => e.symm_apply_apply v ▸ h.map_relIso e.symm, fun h => h.map_relIso e⟩

/-- Visiting black-white pebbling price is invariant under graph isomorphism. -/
theorem blackWhitePebblingPrice_relIso (e : G.Adj ≃r H.Adj) (v : V) :
    blackWhitePebblingPrice H (e v) = blackWhitePebblingPrice G v :=
  le_antisymm
    (ENat.iInf_subtype_natCast_mono (d := fun s => s) fun _ =>
      (blackWhitePebblable_relIso_iff e).2)
    (ENat.iInf_subtype_natCast_mono (d := fun s => s) fun _ =>
      (blackWhitePebblable_relIso_iff e).1)

/-- Persistent black-white pebbling price is invariant under graph isomorphism. -/
theorem persistentBlackWhitePebblingPrice_relIso (e : G.Adj ≃r H.Adj) (v : V) :
    persistentBlackWhitePebblingPrice H (e v) = persistentBlackWhitePebblingPrice G v :=
  le_antisymm
    (ENat.iInf_subtype_natCast_mono (d := fun s => s) fun _ =>
      (persistentBlackWhitePebblable_relIso_iff e).2)
    (ENat.iInf_subtype_natCast_mono (d := fun s => s) fun _ =>
      (persistentBlackWhitePebblable_relIso_iff e).1)

end Map

/-! ## Exact black-white prices of the directed path -/

/-- The source of the directed path has visiting black-white pebbling price `1`. -/
theorem blackWhitePebblingPrice_pathDigraph_zero :
    blackWhitePebblingPrice pathDigraph 0 = 1 :=
  blackWhitePebblingPrice_eq_one_of_source fun _ => pathDigraph_source

/-- The source of the directed path has persistent black-white pebbling price `1`. -/
theorem persistentBlackWhitePebblingPrice_pathDigraph_zero :
    persistentBlackWhitePebblingPrice pathDigraph 0 = 1 :=
  persistentBlackWhitePebblingPrice_eq_one_of_source fun _ => pathDigraph_source

/-- Every non-source vertex of the directed path has visiting black-white pebbling price `2`. -/
theorem blackWhitePebblingPrice_pathDigraph_succ (v : ℕ) :
    blackWhitePebblingPrice pathDigraph (v + 1) = 2 :=
  blackWhitePebblingPrice_eq
    (blackPebblable_pathDigraph (v + 1)).persistentBlackWhitePebblable.blackWhitePebblable
    fun _ h => h.two_le_of_adj pathDigraph_irrefl (u := v) (by simp)

/-- Every non-source vertex of the directed path has persistent black-white pebbling price `2`. -/
theorem persistentBlackWhitePebblingPrice_pathDigraph_succ (v : ℕ) :
    persistentBlackWhitePebblingPrice pathDigraph (v + 1) = 2 :=
  persistentBlackWhitePebblingPrice_eq
    (blackPebblable_pathDigraph (v + 1)).persistentBlackWhitePebblable
    fun _ h => h.blackWhitePebblable.two_le_of_adj pathDigraph_irrefl (u := v) (by simp)

end Cslib.Pebbling
