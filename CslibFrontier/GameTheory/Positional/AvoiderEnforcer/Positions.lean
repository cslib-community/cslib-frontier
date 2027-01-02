/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer

/-!
# Avoider-enforcer games: positions as sets of cells

To prove that a player wins an avoider-enforcer game, it is convenient to describe a position by
two sets of cells: the set `F` of free cells, and the set `M` of cells claimed by the avoider; the
other cells are claimed by the enforcer, and do not matter.
`Cslib.GameTheory.Positional.AvoiderWinsAt A p F M` is backward induction over these positions, and
`Cslib.GameTheory.Positional.avoiderWins_iff_avoiderWinsAt` shows that from the empty board it
agrees with `Cslib.GameTheory.Positional.AvoiderWins`.

`Cslib.GameTheory.Positional.EnforcerWinsAt A p F M` is the same for the enforcer. The game is
determined: exactly one of the two players can force a win
(`Cslib.GameTheory.Positional.not_avoiderWinsAt_iff`). Both predicates delegate their determinacy
and transfer theorems to the generic positional-game layer
(`Cslib.GameTheory.Positional.Positions`).

## Main definitions

* `Cslib.GameTheory.Positional.AvoiderWinsAt`, `Cslib.GameTheory.Positional.EnforcerWinsAt`: the
  avoider, respectively the enforcer, can force a win from a position.
* `Cslib.GameTheory.Positional.avoiderCells`: the cells claimed by the avoider on a board.

## Main results

* `Cslib.GameTheory.Positional.avoiderWins_iff_avoiderWinsAt`: from the empty board, the two
  descriptions of the game agree.
* `Cslib.GameTheory.Positional.not_avoiderWinsAt_iff`: the game is determined.
* `Cslib.GameTheory.Positional.AvoiderWinsAt.transfer`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.transfer`: only the final positions matter.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.GameTheory.Positional

variable {C J : Type*} [DecidableEq C]

/-- `AvoiderWinsAt A p F M`: in the avoider-enforcer game with avoider sets `A j`, the avoider can
force a win from the position whose free cells are `F` and in which the avoider has claimed the
cells `M`, with the player `p` to move. -/
inductive AvoiderWinsAt (A : J → Finset C) : Role → Finset C → Finset C → Prop
  /-- When no cell is free, the avoider wins unless they hold an avoider set. -/
  | done {p : Role} {F M : Finset C} : F = ∅ → (∀ j, ¬ A j ⊆ M) → AvoiderWinsAt A p F M
  /-- The avoider claims a free cell after which they can still force a win. -/
  | avoider {F M : Finset C} (x : C) :
      x ∈ F → AvoiderWinsAt A .enforcer (F.erase x) (insert x M) → AvoiderWinsAt A .avoider F M
  /-- Whichever free cell the enforcer claims, the avoider can still force a win. -/
  | enforcer {F M : Finset C} :
      F.Nonempty → (∀ x ∈ F, AvoiderWinsAt A .avoider (F.erase x) M) →
        AvoiderWinsAt A .enforcer F M

/-- `EnforcerWinsAt A p F M`: the enforcer can force a win from the position of
`Cslib.GameTheory.Positional.AvoiderWinsAt A p F M`. -/
inductive EnforcerWinsAt (A : J → Finset C) : Role → Finset C → Finset C → Prop
  /-- When no cell is free, the enforcer wins when the avoider holds an avoider set. -/
  | done {p : Role} {F M : Finset C} : F = ∅ → (∃ j, A j ⊆ M) → EnforcerWinsAt A p F M
  /-- Whichever free cell the avoider claims, the enforcer can still force a win. -/
  | avoider {F M : Finset C} :
      F.Nonempty → (∀ x ∈ F, EnforcerWinsAt A .enforcer (F.erase x) (insert x M)) →
        EnforcerWinsAt A .avoider F M
  /-- The enforcer claims a free cell after which they can still force a win. -/
  | enforcer {F M : Finset C} (x : C) :
      x ∈ F → EnforcerWinsAt A .avoider (F.erase x) M → EnforcerWinsAt A .enforcer F M

/-- Equivalence between `AvoiderWinsAt` and the generic `OwnerWinsAt`. -/
theorem avoiderWinsAt_iff_ownerWinsAt {A : J → Finset C} {p : Role} {F M : Finset C} :
    AvoiderWinsAt A p F M ↔ OwnerWinsAt (fun S => ∀ j, ¬ A j ⊆ S) p.toSide F M := by
  constructor
  · intro h
    induction h with
    | done hF hl => exact .done hF hl
    | avoider x hx _ ih => exact .owner x hx ih
    | enforcer hne _ ih => exact .opponent hne ih
  · intro h
    generalize hs : p.toSide = s at h
    induction h generalizing p with
    | done hF hl => exact .done hF hl
    | owner x hx _ ih =>
      cases p with
      | avoider => exact .avoider x hx (ih rfl)
      | enforcer => cases hs
    | opponent hne _ ih =>
      cases p with
      | enforcer => exact .enforcer hne fun x hx => ih x hx rfl
      | avoider => cases hs

/-- Equivalence between `EnforcerWinsAt` and the generic `OpponentWinsAt`. -/
theorem enforcerWinsAt_iff_opponentWinsAt {A : J → Finset C} {p : Role} {F M : Finset C} :
    EnforcerWinsAt A p F M ↔ OpponentWinsAt (fun S => ∃ j, A j ⊆ S) p.toSide F M := by
  constructor
  · intro h
    induction h with
    | done hF hl => exact .done hF hl
    | avoider hne _ ih => exact .owner hne ih
    | enforcer x hx _ ih => exact .opponent x hx ih
  · intro h
    generalize hs : p.toSide = s at h
    induction h generalizing p with
    | done hF hl => exact .done hF hl
    | owner hne _ ih =>
      cases p with
      | avoider => exact .avoider hne fun x hx => ih x hx rfl
      | enforcer => cases hs
    | opponent x hx _ ih =>
      cases p with
      | enforcer => exact .enforcer x hx (ih rfl)
      | avoider => cases hs

/-! ### Boards as positions -/

section Boards

variable {cells : Finset C} {A : J → Finset C}

/-- The cells of a board claimed by the avoider. -/
@[expose] def avoiderCells (cells : Finset C) (B : Board Role C) : Finset C :=
  claimedCells cells .avoider B

omit [DecidableEq C] in
theorem mem_avoiderCells {B : Board Role C} {x : C} :
    x ∈ avoiderCells cells B ↔ x ∈ cells ∧ B x = some .avoider :=
  mem_claimedCells

omit [DecidableEq C] in
theorem disjoint_freeCells_avoiderCells (B : Board Role C) :
    Disjoint (freeCells cells B) (avoiderCells cells B) :=
  disjoint_freeCells_claimedCells .avoider B

omit [DecidableEq C] in
/-- The avoider's cells depend only on the board's cells of the game. -/
theorem avoiderCells_congr {B B' : Board Role C} (h : ∀ x ∈ cells, B x = B' x) :
    avoiderCells cells B = avoiderCells cells B' :=
  claimedCells_congr h

/-- A cell of the game that the avoider claims is the avoider's. -/
theorem avoiderCells_claim_avoider {B : Board Role C} {x : C} (hx : x ∈ cells) :
    avoiderCells cells (B.claim x .avoider) = insert x (avoiderCells cells B) :=
  claimedCells_claim_self hx

/-- A free cell that the enforcer claims leaves the avoider's cells unchanged. -/
theorem avoiderCells_claim_enforcer {B : Board Role C} {x : C} (hx : B x = none) :
    avoiderCells cells (B.claim x .enforcer) = avoiderCells cells B :=
  claimedCells_claim_ne (by decide) hx

/-- **The two descriptions of the game agree**: from the empty board, the avoider can force a win
exactly when they can from the position in which every cell is free. -/
theorem avoiderWins_iff_avoiderWinsAt {p : Role} :
    AvoiderWins cells A p (fun _ => none) ↔ AvoiderWinsAt A p cells ∅ := by
  rw [avoiderWins_iff_boardWins, avoiderWinsAt_iff_ownerWinsAt]
  refine boardWins_iff_ownerWinsAt (by decide) fun B hB => ?_
  simp only [AvoiderLost, claimedCells, Finset.subset_iff, Finset.mem_filter, not_exists]
  exact forall_congr' fun j => not_congr
    ⟨fun h x hx => ⟨hB x (h x hx), h x hx⟩, fun h x hx => (h hx).2⟩

end Boards

/-! ### Determinacy -/

section Determinacy

variable {A : J → Finset C}

/-- When no cell is free, the avoider wins exactly when they hold no avoider set. -/
theorem avoiderWinsAt_empty_iff {p : Role} {M : Finset C} :
    AvoiderWinsAt A p ∅ M ↔ ∀ j, ¬ A j ⊆ M :=
  avoiderWinsAt_iff_ownerWinsAt.trans ownerWinsAt_empty_iff

/-- At most one player can force a win. -/
theorem EnforcerWinsAt.not_avoiderWinsAt {p : Role} {F M : Finset C}
    (hE : EnforcerWinsAt A p F M) : ¬ AvoiderWinsAt A p F M := by
  rw [avoiderWinsAt_iff_ownerWinsAt]
  have h : (fun S : Finset C => ¬ ∀ j, ¬ A j ⊆ S) = fun S => ∃ j, A j ⊆ S :=
    funext fun _ => propext (by simp)
  exact OpponentWinsAt.not_ownerWinsAt (h ▸ enforcerWinsAt_iff_opponentWinsAt.1 hE)

/-- **Avoider-enforcer games are determined**: the avoider cannot force a win exactly when the
enforcer can. -/
theorem not_avoiderWinsAt_iff {p : Role} {F M : Finset C} :
    ¬ AvoiderWinsAt A p F M ↔ EnforcerWinsAt A p F M := by
  rw [avoiderWinsAt_iff_ownerWinsAt, enforcerWinsAt_iff_opponentWinsAt, not_ownerWinsAt_iff]
  have h : (fun S : Finset C => ¬ ∀ j, ¬ A j ⊆ S) = fun S => ∃ j, A j ⊆ S :=
    funext fun _ => propext (by simp)
  rw [h]

end Determinacy

/-! ### Changing the avoider sets -/

section Transfer

variable {J' : Type*} {A : J → Finset C} {B : J' → Finset C} {S S' : Finset C}

/-- **Only the final positions matter**, for the avoider: the avoider, holding the cells `S` in
addition to `M`, wins with the avoider sets `A` from the free cells `F`; then, holding `S'` instead
of `S`, they win with the avoider sets `B`, if every final position reachable from `F` and `M` that
avoids `A` with `S` also avoids `B` with `S'`. -/
theorem AvoiderWinsAt.transfer {p : Role} {F M : Finset C}
    (h : ∀ N ⊆ M ∪ F, (∀ j, ¬ A j ⊆ N ∪ S) → ∀ j', ¬ B j' ⊆ N ∪ S')
    (hw : AvoiderWinsAt A p F (M ∪ S)) : AvoiderWinsAt B p F (M ∪ S') :=
  avoiderWinsAt_iff_ownerWinsAt.2
    (OwnerWinsAt.transfer h (avoiderWinsAt_iff_ownerWinsAt.1 hw))

/-- **Only the final positions matter**, for the enforcer, as in
`Cslib.GameTheory.Positional.AvoiderWinsAt.transfer`. -/
theorem EnforcerWinsAt.transfer {p : Role} {F M : Finset C}
    (h : ∀ N ⊆ M ∪ F, (∃ j, A j ⊆ N ∪ S) → ∃ j', B j' ⊆ N ∪ S')
    (hw : EnforcerWinsAt A p F (M ∪ S)) : EnforcerWinsAt B p F (M ∪ S') :=
  enforcerWinsAt_iff_opponentWinsAt.2
    (OpponentWinsAt.transfer h (enforcerWinsAt_iff_opponentWinsAt.1 hw))

/-- **Only the losing sets matter**: if the avoider holds no set of the family `B` whenever they
hold no set of the family `A`, then the avoider wins with the avoider sets `B` wherever they win
with the avoider sets `A`. -/
theorem AvoiderWinsAt.of_sets (h : ∀ M, (∀ j, ¬ A j ⊆ M) → ∀ j', ¬ B j' ⊆ M) {p : Role}
    {F M : Finset C} (hw : AvoiderWinsAt A p F M) : AvoiderWinsAt B p F M :=
  avoiderWinsAt_iff_ownerWinsAt.2
    (OwnerWinsAt.of_win h (avoiderWinsAt_iff_ownerWinsAt.1 hw))

end Transfer

end Cslib.GameTheory.Positional
