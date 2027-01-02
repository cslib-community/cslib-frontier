/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.Positions

/-!
# Avoider-enforcer games

In an avoider-enforcer game on a set of cells with given *avoider sets* `A j`, the two players, the
*avoider* and the *enforcer*, alternately claim a free cell until every cell is claimed. The avoider
loses (`Cslib.GameTheory.Positional.AvoiderLost`) when they have claimed all cells of one of the
avoider sets, and wins otherwise [Gledel and Oijid, Section 1.2, p. 34:3][GledelOijid2023]. There
the avoider moves first; here either player may.

`Cslib.GameTheory.Positional.AvoiderWins cells A p B` is backward induction over boards: the avoider
can force a win from the board `B` with the player `p` to move. A full board is won by the avoider
unless they have lost; the avoider, to move, needs one free cell after whose claim they can still
force a win; and the enforcer, to move, must leave the avoider able to force a win whichever free
cell they claim.

`Cslib.GameTheory.Positional.avoiderEnforcerGame` is the same game as a positional game of perfect
information (`Cslib.GameTheory.Positional.game`), and
`Cslib.GameTheory.Positional.avoiderWins_iff_exists_isWinning` shows that `AvoiderWins` from the
empty board is the existence of a winning strategy for the avoider: the board-based induction agrees
with backward induction over plays (`Cslib.GameTheory.Positional.avoiderWins_iff_canWin`), and the
number of cells bounds the number of moves.

Boundary cases: on a board without cells the avoider wins unless some avoider set is empty, and an
empty avoider set makes the avoider lose every play.

## Main definitions

* `Cslib.GameTheory.Positional.Role`: the avoider and the enforcer.
* `Cslib.GameTheory.Positional.AvoiderLost`: the avoider has claimed all cells of an avoider set.
* `Cslib.GameTheory.Positional.AvoiderWins`: the avoider can force a win from a board.
* `Cslib.GameTheory.Positional.avoiderEnforcerGame`: the avoider-enforcer game as a game of perfect
  information.

## Main results

* `Cslib.GameTheory.Positional.avoiderWins_iff_of_full`,
  `Cslib.GameTheory.Positional.avoiderWins_avoider_iff`,
  `Cslib.GameTheory.Positional.avoiderWins_enforcer_iff`: the three cases of the induction.
* `Cslib.GameTheory.Positional.avoiderWins_iff_canWin`: the induction over boards agrees with
  backward induction over plays.
* `Cslib.GameTheory.Positional.avoiderWins_iff_exists_isWinning`: the avoider can force a win from
  the empty board exactly when they have a winning strategy.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.GameTheory.Positional

/-- The two players of an avoider-enforcer game. -/
inductive Role
  | avoider
  | enforcer
  deriving DecidableEq

/-- The other player. -/
@[expose] def Role.other : Role → Role
  | .avoider => .enforcer
  | .enforcer => .avoider

/-- The player to move after `n` moves when `first` moves first. -/
@[expose] def Role.turn (first : Role) (n : ℕ) : Role := if Even n then first else first.other

/-- Map avoider-enforcer roles onto the generic positional-game sides (`avoider ↦ owner`,
`enforcer ↦ opponent`). -/
@[expose] def Role.toSide : Role → Side
  | .avoider => .owner
  | .enforcer => .opponent

@[simp] theorem Role.other_other (p : Role) : p.other.other = p := by
  cases p <;> rfl

theorem Role.turn_succ (first : Role) (n : ℕ) : first.turn (n + 1) = (first.turn n).other := by
  by_cases h : Even n <;> simp [Role.turn, h, Nat.even_add_one]

@[simp] theorem Role.toSide_other (p : Role) : p.other.toSide = p.toSide.other := by
  cases p <;> rfl

theorem Role.toSide_turn (first : Role) (n : ℕ) : (first.turn n).toSide = first.toSide.turn n := by
  by_cases h : Even n <;> simp [Role.turn, Side.turn, h]

variable {C J : Type*} [DecidableEq C]

/-- The avoider has lost on the board `B` when they have claimed all cells of an avoider set. -/
@[expose] def AvoiderLost (A : J → Finset C) (B : Board Role C) : Prop :=
  ∃ j, ∀ x ∈ A j, B x = some .avoider

instance [Fintype J] (A : J → Finset C) (B : Board Role C) : Decidable (AvoiderLost A B) := by
  unfold AvoiderLost
  infer_instance

/-- `AvoiderWins cells A p B`: in the avoider-enforcer game on the cells `cells` with avoider sets
`A j`, the avoider can force a win from the board `B` with the player `p` to move. -/
inductive AvoiderWins (cells : Finset C) (A : J → Finset C) : Role → Board Role C → Prop
  /-- A full board is won by the avoider unless they have lost. -/
  | done {p : Role} {B : Board Role C} :
      (∀ x ∈ cells, B x ≠ none) → ¬ AvoiderLost A B → AvoiderWins cells A p B
  /-- The avoider claims a free cell after which they can still force a win. -/
  | avoider {B : Board Role C} (x : C) : x ∈ cells →
      B x = none → AvoiderWins cells A .enforcer (B.claim x .avoider) →
        AvoiderWins cells A .avoider B
  /-- Whichever free cell the enforcer claims, the avoider can still force a win. -/
  | enforcer {B : Board Role C} :
      (∃ x ∈ cells, B x = none) →
        (∀ x ∈ cells, B x = none → AvoiderWins cells A .avoider (B.claim x .enforcer)) →
          AvoiderWins cells A .enforcer B

variable {cells : Finset C} {A : J → Finset C} {B : Board Role C}

/-- Equivalence between `AvoiderWins` and the generic board-level predicate `BoardWins`. -/
theorem avoiderWins_iff_boardWins {p : Role} :
    AvoiderWins cells A p B ↔
      BoardWins cells (fun B => ¬ AvoiderLost A B) .avoider .enforcer p.toSide B := by
  constructor
  · intro h
    induction h with
    | done hF hl => exact .done hF hl
    | avoider x hc hx _ ih => exact .owner x hc hx ih
    | enforcer hne _ ih => exact .opponent hne ih
  · intro h
    generalize hs : p.toSide = s at h
    induction h generalizing p with
    | done hF hl => exact .done hF hl
    | owner x hc hx _ ih =>
      cases p with
      | avoider => exact .avoider x hc hx (ih rfl)
      | enforcer => cases hs
    | opponent hne _ ih =>
      cases p with
      | enforcer => exact .enforcer hne fun x hc hx => ih x hc hx rfl
      | avoider => cases hs

/-- On a full board, the avoider wins unless they have lost. -/
theorem avoiderWins_iff_of_full {p : Role} (hB : ∀ x ∈ cells, B x ≠ none) :
    AvoiderWins cells A p B ↔ ¬ AvoiderLost A B :=
  avoiderWins_iff_boardWins.trans (boardWins_iff_of_full hB)

/-- The avoider, to move on a board with a free cell, wins when some claim lets them still force a
win. -/
theorem avoiderWins_avoider_iff (hB : ∃ x ∈ cells, B x = none) :
    AvoiderWins cells A .avoider B ↔
      ∃ x ∈ cells, B x = none ∧ AvoiderWins cells A .enforcer (B.claim x .avoider) := by
  simp only [avoiderWins_iff_boardWins, Role.toSide, boardWins_owner_iff hB]

/-- The enforcer, to move on a board with a free cell, loses when every claim lets the avoider still
force a win. -/
theorem avoiderWins_enforcer_iff (hB : ∃ x ∈ cells, B x = none) :
    AvoiderWins cells A .enforcer B ↔
      ∀ x ∈ cells, B x = none → AvoiderWins cells A .avoider (B.claim x .enforcer) := by
  simp only [avoiderWins_iff_boardWins, Role.toSide, boardWins_opponent_iff hB]

/-- **The avoider-enforcer game as a game of perfect information**, the player `first` moving
first: a finished play is won by the first player (`true`) when they are the avoider and the avoider
has not lost, or the enforcer and the avoider has lost. -/
@[expose] def avoiderEnforcerGame [Fintype J] (cells : Finset C) (A : J → Finset C)
    (first : Role) : PerfectInfoGame C :=
  game cells first first.other fun B => decide (¬ AvoiderLost A B) == (first == .avoider)

private theorem avoiderEnforcerGame_eq_boardGame [Fintype J] (first : Role) :
    avoiderEnforcerGame cells A first =
      boardGame cells (fun B => ¬ AvoiderLost A B) .avoider .enforcer first.toSide := by
  cases first <;> rfl

/-- **Backward induction over boards agrees with backward induction over plays**: after the moves
`x` of a play, with at most `k` moves left, the avoider can force a win from the board of `x`
exactly when the avoider, as a player of `avoiderEnforcerGame`, can force a win from `x` in `k`
moves. -/
theorem avoiderWins_iff_canWin [Fintype J] (first : Role) :
    ∀ (k : ℕ) (x : List C), x ∈ (avoiderEnforcerGame cells A first).tree →
      cells.card ≤ x.length + k →
      (AvoiderWins cells A (first.turn x.length) (Board.ofHistory first first.other x) ↔
        (avoiderEnforcerGame cells A first).CanWin (first == .avoider) k x) := by
  intro k x hx hk
  rw [avoiderWins_iff_boardWins, Role.toSide_turn]
  cases first with
  | avoider =>
    exact boardWins_iff_canWin (cells := cells) (W := fun B => ¬ AvoiderLost A B)
      (owner := .avoider) (opponent := .enforcer) .owner k x hx hk
  | enforcer =>
    exact boardWins_iff_canWin (cells := cells) (W := fun B => ¬ AvoiderLost A B)
      (owner := .avoider) (opponent := .enforcer) .opponent k x hx hk

/-- **The avoider can force a win from the empty board exactly when they have a winning
strategy** in `avoiderEnforcerGame`, in which the avoider is the first player (`true`) exactly when
`first` is the avoider. -/
theorem avoiderWins_iff_exists_isWinning [Fintype J] (first : Role) :
    AvoiderWins cells A first (fun _ => none) ↔
      ∃ σ : (avoiderEnforcerGame cells A first).Strategy (first == .avoider), σ.IsWinning := by
  rw [avoiderWins_iff_boardWins]
  cases first with
  | avoider =>
    exact boardWins_iff_exists_isWinning (cells := cells) (W := fun B => ¬ AvoiderLost A B)
      (owner := .avoider) (opponent := .enforcer) .owner
  | enforcer =>
    exact boardWins_iff_exists_isWinning (cells := cells) (W := fun B => ¬ AvoiderLost A B)
      (owner := .avoider) (opponent := .enforcer) .opponent

end Cslib.GameTheory.Positional
