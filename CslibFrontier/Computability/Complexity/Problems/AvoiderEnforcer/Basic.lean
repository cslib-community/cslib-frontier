/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# The avoider-enforcer decision problem

An instance of the avoider-enforcer game (`Cslib.Complexity.AvoiderEnforcerInstance`) lists the
cells of the board and the avoider sets as natural numbers, and says whether the avoider moves
first. `Cslib.Complexity.AvoiderEnforcer` is the set of instances on which the avoider has a winning
strategy [Gledel and Oijid, Problem 1][GledelOijid2023], stated by the backward induction
`Cslib.GameTheory.Positional.AvoiderWins` on the set of the listed cells.
`Cslib.Complexity.mem_AvoiderEnforcer_iff_exists_isWinning` restates it as the existence of a
winning strategy in the avoider-enforcer game as a game of perfect information.

Boundary cases: repeated cells are one cell, and entries of avoider sets that are not cells are
ignored; an empty avoider set, or one all of whose entries are not cells, makes the avoider lose
every play; on a board without cells the avoider wins unless such a set is given.

## Main definitions

* `Cslib.Complexity.AvoiderEnforcerInstance`: an instance of the avoider-enforcer game.
* `Cslib.Complexity.AvoiderEnforcerInstance.board`,
  `Cslib.Complexity.AvoiderEnforcerInstance.avoiderSets`: its cells and avoider sets as sets.
* `Cslib.Complexity.encAvoiderEnforcer`: polynomial-time encoding of `AvoiderEnforcerInstance`.
* `Cslib.Complexity.AvoiderEnforcer`: the instances on which the avoider has a winning strategy.

## Main results

* `Cslib.Complexity.mem_AvoiderEnforcer_iff_exists_isWinning`: membership is the existence of a
  winning strategy for the avoider.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.Complexity

open GameTheory.Positional

/-- An instance of the avoider-enforcer game: the cells of the board, the avoider sets (lists of
cells; entries that are not cells are ignored), and whether the avoider moves first. -/
@[ext]
structure AvoiderEnforcerInstance where
  /-- The cells of the board. -/
  cells : List ℕ
  /-- The avoider sets. -/
  sets : List (List ℕ)
  /-- Whether the avoider moves first. -/
  avoiderFirst : Bool
  deriving DecidableEq, Repr

/-- Encoding of `AvoiderEnforcerInstance` as a triple `(cells, sets, avoiderFirst)`. -/
enc_structure encAvoiderEnforcer : AvoiderEnforcerInstance where
  cells : (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat),
  sets : (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)),
  avoiderFirst : Turing.MultiTapeTM.encBool

attribute [fun_prop] encAvoiderEnforcer_cells_polyTime encAvoiderEnforcer_sets_polyTime
  encAvoiderEnforcer_avoiderFirst_polyTime encAvoiderEnforcer_mk_polyTime

namespace AvoiderEnforcerInstance

/-- The cells of an instance, as a set. -/
@[expose] def board (x : AvoiderEnforcerInstance) : Finset ℕ := x.cells.toFinset

/-- The avoider sets of an instance, as sets of cells: entries that are not cells are dropped. -/
@[expose] def avoiderSets (x : AvoiderEnforcerInstance) : Fin x.sets.length → Finset ℕ :=
  fun j => x.sets[j].toFinset ∩ x.board

/-- The player who moves first. -/
@[expose] def first (x : AvoiderEnforcerInstance) : Role :=
  if x.avoiderFirst then .avoider else .enforcer

end AvoiderEnforcerInstance

/-- **The avoider-enforcer problem** [Gledel and Oijid, Problem 1][GledelOijid2023]: the instances
on which the avoider can force a win from the empty board. -/
@[expose]
def AvoiderEnforcer : Set AvoiderEnforcerInstance :=
  {x | AvoiderWins x.board x.avoiderSets x.first fun _ => none}

theorem mem_AvoiderEnforcer {x : AvoiderEnforcerInstance} :
    x ∈ AvoiderEnforcer ↔ AvoiderWins x.board x.avoiderSets x.first fun _ => none :=
  Iff.rfl

/-- **Membership is the existence of a winning strategy** for the avoider, the first player
(`true`) of `avoiderEnforcerGame` exactly when they move first. -/
theorem mem_AvoiderEnforcer_iff_exists_isWinning {x : AvoiderEnforcerInstance} :
    x ∈ AvoiderEnforcer ↔
      ∃ σ : (avoiderEnforcerGame x.board x.avoiderSets x.first).Strategy (x.first == .avoider),
        σ.IsWinning :=
  avoiderWins_iff_exists_isWinning x.first

/-- On a board without cells the avoider wins when there are no avoider sets, and loses to an empty
avoider set. -/
private example :
    (⟨[], [], true⟩ : AvoiderEnforcerInstance) ∈ AvoiderEnforcer ∧
      (⟨[], [[]], false⟩ : AvoiderEnforcerInstance) ∉ AvoiderEnforcer := by
  refine ⟨mem_AvoiderEnforcer.2 (.done (by simp [AvoiderEnforcerInstance.board])
    fun ⟨j, _⟩ => absurd j.isLt (by simp)), fun h => (avoiderWins_iff_of_full
      (by simp [AvoiderEnforcerInstance.board])).1 (mem_AvoiderEnforcer.1 h)
      ⟨⟨0, by simp⟩, by simp [AvoiderEnforcerInstance.avoiderSets]⟩⟩

end Cslib.Complexity
