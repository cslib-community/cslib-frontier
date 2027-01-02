/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.PerfectInfoGame
public import CslibFrontier.GameTheory.Positional.Basic
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.PolyTime

/-!
# Positional games with a polynomial-time winning rule are in `PSPACE`

A family of positional games (`Cslib.GameTheory.Positional.game`), one for each instance, whose
cells are a list of numbers is given by computable rules
(`Cslib.Complexity.PositionalGame.family`): the candidate moves are the cells, and a cell is legal
when it has not been claimed. So the instances on which a given player has a winning strategy form a
problem in `PSPACE` when the cells, the winning rule on the boards of plays and the player are
polynomial-time (`Cslib.Complexity.PositionalGame.exists_isWinning_mem_PSPACE`).

`Cslib.Complexity.PositionalGame.setCompleted` and
`Cslib.Complexity.PositionalGame.setCompleted_iff` factor the common polynomial-time check of
whether a player has claimed every in-board cell of some set in a hypergraph (shared by
`AvoiderEnforcer` and `MakerBreaker`).

## Main definitions

* `Cslib.Complexity.PositionalGame.family`: a family of positional games as a family of games given
  by computable rules.
* `Cslib.Complexity.PositionalGame.setCompleted`: whether the player moving on `ownerFirst` turns
  has completed some set from `sets` restricted to `cells`.

## Main results

* `Cslib.Complexity.PositionalGame.setCompleted_iff`: `setCompleted` agrees with set completion on
  `Board.ofHistory`.
* `Cslib.Complexity.PositionalGame.exists_isWinning_mem_PSPACE`: the instances on which a given
  player has a winning strategy form a problem in `PSPACE`.
-/

@[expose] public section

namespace Cslib.Complexity

namespace PositionalGame

open GameTheory GameTheory.Positional Turing.MultiTapeTM

variable {α : Type} {P : Type*}

/-- Whether the player moving at even positions (`ownerFirst = true`) or odd positions
(`ownerFirst = false`) of `h` has claimed every in-board cell of some set in `sets`. -/
def setCompleted (cells : List ℕ) (sets : List (List ℕ)) (ownerFirst : Bool) (h : List ℕ) : Bool :=
  sets.any fun s => s.all fun c =>
    !decide (c ∈ cells) || (decide (c ∈ h) && ((h.idxOf c % 2 == 0) == ownerFirst))

private theorem ofHistory_eq_owner_iff {owner opponent : P} (hne : opponent ≠ owner)
    {ownerFirst : Bool} {h : List ℕ} {c : ℕ} :
    Board.ofHistory (if ownerFirst then owner else opponent)
        (if ownerFirst then opponent else owner) h c = some owner ↔
      c ∈ h ∧ (h.idxOf c % 2 == 0) = ownerFirst := by
  simp only [Board.ofHistory, Nat.even_iff]
  by_cases hc : c ∈ h <;> cases ownerFirst <;> by_cases he : h.idxOf c % 2 = 0 <;>
    simp [hc, he, hne]

/-- `setCompleted` holds iff `owner` has claimed every in-board cell of some set in `sets` on
`Board.ofHistory`. -/
theorem setCompleted_iff {owner opponent : P} (hne : opponent ≠ owner)
    {cells : List ℕ} {sets : List (List ℕ)} {ownerFirst : Bool} {h : List ℕ} :
    setCompleted cells sets ownerFirst h = true ↔
      ∃ j : Fin sets.length, ∀ c ∈ sets[j].toFinset ∩ cells.toFinset,
        Board.ofHistory (if ownerFirst then owner else opponent)
          (if ownerFirst then opponent else owner) h c = some owner := by
  simp only [setCompleted, ofHistory_eq_owner_iff hne, List.any_eq_true, List.all_eq_true,
    Finset.mem_inter, List.mem_toFinset, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_imp]
  constructor
  · rintro ⟨s, hs, hw⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    exact ⟨⟨j, hj⟩, fun c hc hcc => (hw c hc).resolve_left (not_not.2 hcc)⟩
  · rintro ⟨j, hj⟩
    refine ⟨_, List.getElem_mem j.isLt, fun c hc => ?_⟩
    by_cases hcc : c ∈ cells
    · exact Or.inr (hj c hc hcc)
    · exact Or.inl hcc

/-- **A family of positional games as a family of games given by computable rules**: the
positional game on the cells `cells x` in which `first x` moves first against `second x` and
`firstWins x` is the winning rule of the first player. The candidate moves are the cells, and a cell
is legal when it has not been claimed. -/
def family (cells : α → List ℕ) (first second : α → P) (firstWins : α → Board P ℕ → Bool) :
    GameFamily α where
  game x := game (cells x).toFinset (first x) (second x) (firstWins x)
  moves := cells
  legal _ h a := !decide (a ∈ h)
  append_mem_tree_iff x h hh a := by
    rw [append_singleton_mem_tree_game hh, List.mem_toFinset]
    simp
  length_le x h hh := (length_le_card hh).trans (List.toFinset_card_le _)

/-- **Positional games with a polynomial-time winning rule are decided in polynomial space**: the
instances on which the player `b x` has a winning strategy form a problem in `PSPACE`, when the
cells, the winning rule on the boards of plays and the player `b` are polynomial-time. -/
theorem exists_isWinning_mem_PSPACE {enc : α ↪ List Bool} {cells : α → List ℕ}
    {first second : α → P} {firstWins : α → Board P ℕ → Bool} {b : α → Bool}
    (hcells : ComputableInPolyTime cells enc (encList encNat))
    (hwins : ComputableInPolyTime
      (fun p : α × List ℕ => firstWins p.1 (Board.ofHistory (first p.1) (second p.1) p.2))
      (encProd enc (encList encNat)) encBool)
    (hb : ComputableInPolyTime b enc encBool) :
    {x | ∃ σ : (game (cells x).toFinset (first x) (second x) (firstWins x)).Strategy (b x),
      σ.IsWinning} ∈ PSPACE enc := by
  have hturn : ComputableInPolyTime
      (fun p : α × List ℕ => ((family cells first second firstWins).game p.1).turn p.2)
      (encProd enc (encList encNat)) encBool := by
    have he : (fun p : α × List ℕ => ((family cells first second firstWins).game p.1).turn p.2) =
        fun p => decide (p.2.length % 2 = 0) := by
      funext p
      simp [family, game, Nat.even_iff]
    rw [he]
    polytime
  have hlegal : ComputableInPolyTime
      (fun p : (α × List ℕ) × ℕ => (family cells first second firstWins).legal p.1.1 p.1.2 p.2)
      (encProd (encProd enc (encList encNat)) encNat) encBool := by
    simp only [family, List.decide_mem_eq_any]
    polytime
  exact (family cells first second firstWins).exists_isWinning_mem_PSPACE b hcells hlegal hturn
    hwins hb

end PositionalGame

end Cslib.Complexity
