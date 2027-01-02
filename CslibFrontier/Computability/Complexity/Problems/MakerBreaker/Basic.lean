/-
Copyright (c) 2027 Peter Selinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.MakerBreaker
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# The Maker-Breaker decision problem

An instance of the Maker-Breaker game (`Cslib.Complexity.MakerBreakerInstance`) lists the cells of
the board and the winning sets as natural numbers, and says whether Maker moves first.
`Cslib.Complexity.MakerBreaker` is the set of instances on which Maker has a winning strategy,
stated by the backward induction `Cslib.GameTheory.Positional.MakerWins` on the set of listed cells.
`Cslib.Complexity.mem_MakerBreaker_iff_exists_isWinning` restates membership as the existence of a
winning strategy in the Maker-Breaker game as a game of perfect information.

Boundary cases: repeated cells are one cell, and entries of winning sets that are not cells are
ignored; an empty winning set, or one all of whose entries are not cells, makes Maker win every
play; on a board without cells Maker wins iff such a winning set is given. The `private` examples at
the end check these cases as well as fork and pairing strategies.

## Main definitions

* `Cslib.Complexity.MakerBreakerInstance`: an instance of the Maker-Breaker game.
* `Cslib.Complexity.MakerBreakerInstance.board`,
  `Cslib.Complexity.MakerBreakerInstance.winningSets`,
  `Cslib.Complexity.MakerBreakerInstance.first`: its cells, winning sets, and first player.
* `Cslib.Complexity.encMakerBreaker`: polynomial-time encoding of `MakerBreakerInstance`.
* `Cslib.Complexity.MakerBreaker`: the instances on which Maker has a winning strategy.

## Main results

* `Cslib.Complexity.mem_MakerBreaker_iff_exists_isWinning`: membership is the existence of a winning
  strategy for Maker.
-/

public section

namespace Cslib.Complexity

open GameTheory.Positional

/-- An instance of the Maker-Breaker game: the cells of the board, the winning sets (lists of cells;
entries that are not cells are ignored), and whether Maker moves first. -/
@[ext]
structure MakerBreakerInstance where
  /-- The cells of the board. -/
  cells : List ℕ
  /-- The winning sets. -/
  sets : List (List ℕ)
  /-- Whether Maker moves first. -/
  makerFirst : Bool
  deriving DecidableEq, Repr

/-- Encoding of `MakerBreakerInstance` as a triple `(cells, sets, makerFirst)`. -/
enc_structure encMakerBreaker : MakerBreakerInstance where
  cells : (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat),
  sets : (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)),
  makerFirst : Turing.MultiTapeTM.encBool

attribute [fun_prop] encMakerBreaker_cells_polyTime encMakerBreaker_sets_polyTime
  encMakerBreaker_makerFirst_polyTime encMakerBreaker_mk_polyTime

namespace MakerBreakerInstance

/-- The cells of an instance, as a set. -/
@[expose] def board (x : MakerBreakerInstance) : Finset ℕ := x.cells.toFinset

/-- The winning sets of an instance, as sets of cells: entries that are not cells are dropped. -/
@[expose] def winningSets (x : MakerBreakerInstance) : Fin x.sets.length → Finset ℕ :=
  fun j => x.sets[j].toFinset ∩ x.board

/-- The player who moves first. -/
@[expose] def first (x : MakerBreakerInstance) : MakerBreakerRole :=
  if x.makerFirst then .maker else .breaker

end MakerBreakerInstance

/-- **The Maker-Breaker decision problem**: the instances on which Maker can force a win from the
empty board. -/
@[expose]
def MakerBreaker : Set MakerBreakerInstance :=
  {x | MakerWins x.board x.winningSets x.first fun _ => none}

theorem mem_MakerBreaker {x : MakerBreakerInstance} :
    x ∈ MakerBreaker ↔ MakerWins x.board x.winningSets x.first fun _ => none :=
  Iff.rfl

/-- **Membership is the existence of a winning strategy** for Maker, the first player (`true`) of
`makerBreakerGame` exactly when Maker moves first. -/
theorem mem_MakerBreaker_iff_exists_isWinning {x : MakerBreakerInstance} :
    x ∈ MakerBreaker ↔
      ∃ σ : (makerBreakerGame x.board x.winningSets x.first).Strategy (x.first == .maker),
        σ.IsWinning :=
  makerWins_iff_exists_isWinning x.first

/-- On a board without cells Maker loses when there are no winning sets, and wins with an empty
winning set. -/
private example :
    (⟨[], [], true⟩ : MakerBreakerInstance) ∉ MakerBreaker ∧
      (⟨[], [[]], false⟩ : MakerBreakerInstance) ∈ MakerBreaker := by
  refine ⟨fun h => ?_, mem_MakerBreaker.2 (.done (by simp [MakerBreakerInstance.board])
    ⟨⟨0, by simp⟩, by simp [MakerBreakerInstance.winningSets]⟩)⟩
  obtain ⟨j, _⟩ := (makerWins_iff_of_full (by simp [MakerBreakerInstance.board])).1
    (mem_MakerBreaker.1 h)
  exact absurd j.isLt (by simp)

/-- On the single cell `1`, with the winning set `{1, 2}` whose entry `2` is not a cell, Maker wins
when Maker moves first and loses when Breaker moves first. -/
private example :
    (⟨[1], [[1, 2]], true⟩ : MakerBreakerInstance) ∈ MakerBreaker ∧
      (⟨[1], [[1, 2]], false⟩ : MakerBreakerInstance) ∉ MakerBreaker := by
  simp only [mem_MakerBreaker, makerWins_iff_makerWinsAt, MakerBreakerInstance.first,
    MakerBreakerInstance.board, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · refine MakerWinsAt.of_one (j := ⟨0, by simp⟩) (c := 1) (by simp) ?_
    simp [MakerBreakerInstance.winningSets, MakerBreakerInstance.board]
  · rw [not_makerWinsAt_iff]
    refine .opponent 1 (by simp) (.done (by simp) fun j hj => ?_)
    have h1 : 1 ∈ (⟨[1], [[1, 2]], false⟩ : MakerBreakerInstance).winningSets j := by
      have : j = ⟨0, by simp⟩ := Fin.ext (by omega)
      subst this
      simp [MakerBreakerInstance.winningSets, MakerBreakerInstance.board]
    exact absurd (hj h1) (by simp)

/-- On `{1, 2, 3}` with winning sets `{1, 2}` and `{1, 3}`, Maker wins moving first by creating a
fork on `{2, 3}`, whereas Breaker wins moving first by claiming `1`. -/
private example :
    (⟨[1, 2, 3], [[1, 2], [1, 3]], true⟩ : MakerBreakerInstance) ∈ MakerBreaker ∧
      (⟨[1, 2, 3], [[1, 2], [1, 3]], false⟩ : MakerBreakerInstance) ∉ MakerBreaker := by
  simp only [mem_MakerBreaker, makerWins_iff_makerWinsAt, MakerBreakerInstance.first,
    MakerBreakerInstance.board, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · refine .owner 1 (by simp) ?_
    refine MakerWinsAt.of_two (j₁ := ⟨0, by simp⟩) (j₂ := ⟨1, by simp⟩) (c₁ := 2) (c₂ := 3)
      (by decide) (by simp) (by simp) ?_ ?_
    · intro x hx
      simp only [MakerBreakerInstance.winningSets, MakerBreakerInstance.board, Finset.mem_inter,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      grind
    · intro x hx
      simp only [MakerBreakerInstance.winningSets, MakerBreakerInstance.board, Finset.mem_inter,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      grind
  · rw [not_makerWinsAt_iff]
    refine .opponent 1 (by simp) ?_
    have hF : (([1, 2, 3] : List ℕ).toFinset).erase 1 = insert 2 (insert 3 ∅) := by decide
    rw [hF]
    refine BreakerWinsAt.of_pair (u := 2) (v := 3) (by decide) (by simp) (by simp)
      (fun N hN _ j hj => ?_) (.done rfl fun j hj => ?_)
    · have h1 : 1 ∈ (⟨[1, 2, 3], [[1, 2], [1, 3]], false⟩ : MakerBreakerInstance).winningSets j := by
        fin_cases j <;> simp [MakerBreakerInstance.winningSets, MakerBreakerInstance.board]
      have h1' := hj h1
      have hN' : N = ∅ := Finset.subset_empty.1 (by simpa using hN)
      subst hN'
      simp at h1'
    · have h1 : 1 ∈ (⟨[1, 2, 3], [[1, 2], [1, 3]], false⟩ : MakerBreakerInstance).winningSets j := by
        fin_cases j <;> simp [MakerBreakerInstance.winningSets, MakerBreakerInstance.board]
      have h1' := hj h1
      simp at h1'

end Cslib.Complexity
