/-
Copyright (c) 2027 Peter Selinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.MakerBreaker.Basic
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.Space.PositionalGame
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.PolyTime

/-!
# The Maker-Breaker problem is in `PSPACE`

The Maker-Breaker game of an instance is a positional game on its cells, and its winning rule is
polynomial-time: after the moves `h`, Maker has won (`Cslib.Complexity.MakerBreaker.won`) when every
cell of some winning set is a move of `h` made by Maker, that is, at an even position when Maker
moved first and at an odd one otherwise. So the problem is in `PSPACE` as a positional game with a
polynomial-time winning rule (`Cslib.Complexity.PositionalGame.exists_isWinning_mem_PSPACE`).

## Main definitions

* `Cslib.Complexity.MakerBreaker.won`: Maker has won after a sequence of moves.

## Main results

* `Cslib.Complexity.MakerBreaker.won_iff`: Maker has won on the board of the moves.
* `Cslib.Complexity.MakerBreaker_mem_PSPACE`: the Maker-Breaker problem is in `PSPACE`.
-/

public section

namespace Cslib.Complexity

namespace MakerBreaker

open GameTheory.Positional Turing.MultiTapeTM

/-- Maker has won after the moves `h`: every cell of some winning set is a move of `h` at an even
position if Maker moved first, and at an odd position otherwise. -/
@[expose] def won (x : MakerBreakerInstance) (h : List ℕ) : Bool :=
  PositionalGame.setCompleted x.cells x.sets x.makerFirst h

/-- **Maker has won on the board of the moves `h`.** -/
theorem won_iff {x : MakerBreakerInstance} {h : List ℕ} :
    won x h = true ↔ MakerWon x.winningSets (Board.ofHistory x.first x.first.other h) := by
  have hother : x.first.other = if x.makerFirst then .breaker else .maker := by
    cases h : x.makerFirst <;> simp [MakerBreakerInstance.first, MakerBreakerRole.other, h]
  rw [won, PositionalGame.setCompleted_iff (owner := MakerBreakerRole.maker)
    (opponent := MakerBreakerRole.breaker) (by decide), hother]
  rfl

private theorem first_beq_maker (x : MakerBreakerInstance) :
    (x.first == .maker) = x.makerFirst := by
  cases h : x.makerFirst <;> simp [MakerBreakerInstance.first, h]

end MakerBreaker

open MakerBreaker GameTheory.Positional Turing.MultiTapeTM ComputableInPolyTime

/-- **The Maker-Breaker problem is in `PSPACE`**: it is a positional game whose winning rule is
polynomial-time. -/
theorem MakerBreaker_mem_PSPACE : MakerBreaker ∈ PSPACE encMakerBreaker := by
  have hset : MakerBreaker = {x | ∃ σ : (game x.cells.toFinset x.first x.first.other
      fun B => decide (MakerWon x.winningSets B) == (x.first == .maker)).Strategy
        (x.first == .maker), σ.IsWinning} := by
    ext x
    exact mem_MakerBreaker_iff_exists_isWinning
  have hwins : (fun p : MakerBreakerInstance × List ℕ =>
      decide (MakerWon p.1.winningSets (Board.ofHistory p.1.first p.1.first.other p.2)) ==
        (p.1.first == .maker)) = fun p => won p.1 p.2 == p.1.makerFirst := by
    funext p
    rw [first_beq_maker]
    congr 1
    by_cases hw : won p.1 p.2 = true
    · simp [hw, won_iff.1 hw]
    · simp [hw, mt won_iff.2 hw]
  have hb : (fun x : MakerBreakerInstance => x.first == .maker) = fun x => x.makerFirst :=
    funext first_beq_maker
  rw [hset]
  refine PositionalGame.exists_isWinning_mem_PSPACE (by polytime) ?_ ?_
  · rw [hwins]
    simp only [won, PositionalGame.setCompleted, List.decide_mem_eq_any]
    polytime
  · rw [hb]
    polytime

end Cslib.Complexity
