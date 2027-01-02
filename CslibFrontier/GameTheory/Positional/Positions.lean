/-
Copyright (c) 2027 Peter Selinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.Basic

/-!
# Positional games: winning positions, determinacy, transfer and renaming

Generalizes the backward-induction and position machinery of positional games to an arbitrary
terminal winning condition `W : Finset C → Prop` on the cells claimed by one distinguished player
(`Cslib.GameTheory.Positional.Side.owner`), while the other player
(`Cslib.GameTheory.Positional.Side.opponent`) merely removes free cells from the board.

Both avoider-enforcer games (`W M := ∀ j, ¬ A j ⊆ M`, with `owner` = avoider) and Maker-Breaker
games (`W M := ∃ j, W j ⊆ M`, with `owner` = Maker) are instances of this layer.

## Main definitions

* `Cslib.GameTheory.Positional.Side`: the two sides of a tracked-set positional game (`owner` and
  `opponent`).
* `Cslib.GameTheory.Positional.BoardWins`: board-level backward induction for an arbitrary board
  winning rule `W : Board P C → Prop`.
* `Cslib.GameTheory.Positional.boardGame`: the corresponding game of perfect information.
* `Cslib.GameTheory.Positional.OwnerWinsAt`, `Cslib.GameTheory.Positional.OpponentWinsAt`:
  position-level backward induction over `(F, M)` (free cells `F` and `owner`'s claimed cells `M`).
* `Cslib.GameTheory.Positional.freeCells`, `Cslib.GameTheory.Positional.claimedCells`: the free
  cells and a player's claimed cells on a board.

## Main results

* `Cslib.GameTheory.Positional.boardWins_iff_canWin`,
  `Cslib.GameTheory.Positional.boardWins_iff_exists_isWinning`: board-level backward induction
  agrees with winning strategies in `boardGame`.
* `Cslib.GameTheory.Positional.boardWins_iff_ownerWinsAt`: board-level and position-level backward
  induction agree from the empty board.
* `Cslib.GameTheory.Positional.not_ownerWinsAt_iff`: determinacy of tracked-set positional games.
* `Cslib.GameTheory.Positional.OwnerWinsAt.transfer`,
  `Cslib.GameTheory.Positional.OpponentWinsAt.transfer`: only final reachable positions matter.
* `Cslib.GameTheory.Positional.ownerWinsAt_map_iff`,
  `Cslib.GameTheory.Positional.opponentWinsAt_map_iff`: renaming cells along an embedding preserves
  the winner.
-/

public section

namespace Cslib.GameTheory.Positional

/-- The two sides of a positional game whose winning condition tests one player's claimed cells:
`owner` is the player whose claimed cells are tracked, and `opponent` is the other player. -/
inductive Side
  | owner
  | opponent
  deriving DecidableEq

/-- The other side. -/
@[expose] def Side.other : Side → Side
  | .owner => .opponent
  | .opponent => .owner

/-- The side to move after `n` moves when `first` moves first. -/
@[expose] def Side.turn (first : Side) (n : ℕ) : Side :=
  if Even n then first else first.other

/-- Select the player value corresponding to a side. -/
@[expose] def Side.choose {P : Type*} (owner opponent : P) : Side → P
  | .owner => owner
  | .opponent => opponent

@[simp] theorem Side.other_other (p : Side) : p.other.other = p := by
  cases p <;> rfl

theorem Side.turn_succ (first : Side) (n : ℕ) : first.turn (n + 1) = (first.turn n).other := by
  by_cases h : Even n <;> simp [Side.turn, h, Nat.even_add_one]

/-! ### Board-level backward induction -/

section BoardLevel

variable {P C : Type*} [DecidableEq C]

/-- `BoardWins cells W owner opponent p B`: in the positional game on `cells` where `owner` wins
a full board iff `W B`, `owner` can force a win from board `B` with side `p` to move. -/
inductive BoardWins (cells : Finset C) (W : Board P C → Prop) (owner opponent : P) :
    Side → Board P C → Prop
  /-- A full board is won by `owner` when `W B` holds. -/
  | done {p : Side} {B : Board P C} :
      (∀ x ∈ cells, B x ≠ none) → W B → BoardWins cells W owner opponent p B
  /-- `owner` claims a free cell after which they can still force a win. -/
  | owner {B : Board P C} (x : C) : x ∈ cells → B x = none →
      BoardWins cells W owner opponent .opponent (B.claim x owner) →
        BoardWins cells W owner opponent .owner B
  /-- Whichever free cell `opponent` claims, `owner` can still force a win. -/
  | opponent {B : Board P C} : (∃ x ∈ cells, B x = none) →
      (∀ x ∈ cells, B x = none →
        BoardWins cells W owner opponent .owner (B.claim x opponent)) →
          BoardWins cells W owner opponent .opponent B

variable {cells : Finset C} {W : Board P C → Prop} {owner opponent : P} {B : Board P C}

/-- On a full board, `owner` wins iff `W B` holds. -/
theorem boardWins_iff_of_full {p : Side} (hB : ∀ x ∈ cells, B x ≠ none) :
    BoardWins cells W owner opponent p B ↔ W B := by
  refine ⟨fun h => ?_, .done hB⟩
  cases h with
  | done _ hW => exact hW
  | owner x hc hx _ => exact absurd hx (hB x hc)
  | opponent hne _ =>
    obtain ⟨x, hc, hx⟩ := hne
    exact absurd hx (hB x hc)

/-- When `owner` moves on a board with a free cell, they win iff some free cell keeps a win. -/
theorem boardWins_owner_iff (hB : ∃ x ∈ cells, B x = none) :
    BoardWins cells W owner opponent .owner B ↔
      ∃ x ∈ cells, B x = none ∧ BoardWins cells W owner opponent .opponent (B.claim x owner) := by
  refine ⟨fun h => ?_, fun ⟨x, hc, hx, hw⟩ => .owner x hc hx hw⟩
  cases h with
  | done hB' _ =>
    obtain ⟨x, hc, hx⟩ := hB
    exact absurd hx (hB' x hc)
  | owner x hc hx hw => exact ⟨x, hc, hx, hw⟩

/-- When `opponent` moves on a board with a free cell, `owner` wins iff every claim keeps a win. -/
theorem boardWins_opponent_iff (hB : ∃ x ∈ cells, B x = none) :
    BoardWins cells W owner opponent .opponent B ↔
      ∀ x ∈ cells, B x = none → BoardWins cells W owner opponent .owner (B.claim x opponent) := by
  refine ⟨fun h => ?_, .opponent hB⟩
  cases h with
  | done hB' _ =>
    obtain ⟨x, hc, hx⟩ := hB
    exact absurd hx (hB' x hc)
  | opponent _ hw => exact hw

/-- The positional game with winning rule `W` as a game of perfect information, where `first`
moves first. -/
@[expose] def boardGame [DecidablePred W] (cells : Finset C) (W : Board P C → Prop)
    (owner opponent : P) (first : Side) : PerfectInfoGame C :=
  game cells (first.choose owner opponent) (first.other.choose owner opponent)
    fun B => decide (W B) == (first == .owner)

private theorem beq_eq_right_iff (d f : Bool) : (d == f) = f ↔ d = true := by
  cases d <;> cases f <;> simp

private theorem mem_of_card_le [DecidablePred W] {first : Side} {x : List C}
    (hx : x ∈ (boardGame cells W owner opponent first).tree) (hk : cells.card ≤ x.length) :
    ∀ a ∈ cells, a ∈ x := fun a ha => by
  by_contra hax
  have := length_le_card ((append_singleton_mem_tree_game hx).2 ⟨ha, hax⟩)
  simp only [List.length_append, List.length_singleton] at this
  omega

private theorem ofHistory_ne_none {p₁ p₂ : P} {x : List C} (h : ∀ a ∈ cells, a ∈ x) :
    ∀ c ∈ cells, Board.ofHistory p₁ p₂ x c ≠ none := fun c hc he =>
  Board.ofHistory_eq_none_iff.1 he (h c hc)

private theorem winner_boardGame [DecidablePred W] {first : Side} (x : List C) :
    (boardGame cells W owner opponent first).winner x = (first == .owner) ↔
      W (Board.ofHistory (first.choose owner opponent) (first.other.choose owner opponent) x) := by
  simp only [boardGame, game, beq_eq_right_iff, decide_eq_true_eq]

private theorem turn_boardGame_iff [DecidablePred W] {first : Side} (x : List C) :
    (boardGame cells W owner opponent first).turn x = (first == .owner) ↔
      first.turn x.length = .owner := by
  simp only [boardGame, game, Side.turn]
  by_cases h : Even x.length <;> cases first <;> simp [h, Side.other]

private theorem choose_turn (first : Side) (n : ℕ) :
    (if Even n then first.choose owner opponent else first.other.choose owner opponent) =
      (first.turn n).choose owner opponent := by
  by_cases h : Even n <;> simp [Side.turn, h]

/-- Board-level backward induction agrees with backward induction over plays in `boardGame`. -/
theorem boardWins_iff_canWin [DecidablePred W] (first : Side) :
    ∀ (k : ℕ) (x : List C), x ∈ (boardGame cells W owner opponent first).tree →
      cells.card ≤ x.length + k →
      (BoardWins cells W owner opponent (first.turn x.length)
          (Board.ofHistory (first.choose owner opponent) (first.other.choose owner opponent) x) ↔
        (boardGame cells W owner opponent first).CanWin (first == .owner) k x) := by
  have hnext := fun {x : List C} (hx : x ∈ (boardGame cells W owner opponent first).tree) {a : C} =>
    append_singleton_mem_tree_game (cells := cells)
      (first := first.choose owner opponent) (second := first.other.choose owner opponent)
      (firstWins := fun B => decide (W B) == (first == .owner)) hx (a := a)
  intro k
  induction k with
  | zero =>
    intro x hx hk
    rw [boardWins_iff_of_full (ofHistory_ne_none (mem_of_card_le hx (by omega))),
      ← winner_boardGame]
    rfl
  | succ k ih =>
    intro x hx hk
    by_cases hall : ∀ a ∈ cells, a ∈ x
    · have hO : (boardGame cells W owner opponent first).IsOver x := (isOver_game_iff hx).2 hall
      rw [PerfectInfoGame.canWin_iff_of_isOver hO, boardWins_iff_of_full (ofHistory_ne_none hall),
        winner_boardGame]
    have hO : ¬ (boardGame cells W owner opponent first).IsOver x := fun h =>
      hall ((isOver_game_iff hx).1 h)
    obtain ⟨c, hc, hcx⟩ : ∃ c ∈ cells, c ∉ x := by simpa using hall
    have hfree : ∃ c ∈ cells,
        Board.ofHistory (first.choose owner opponent) (first.other.choose owner opponent) x c =
          none :=
      ⟨c, hc, Board.ofHistory_eq_none_iff.2 hcx⟩
    have hstep : ∀ a ∈ cells, a ∉ x →
        (BoardWins cells W owner opponent (first.turn x.length).other
            ((Board.ofHistory (first.choose owner opponent) (first.other.choose owner opponent) x).claim
              a ((first.turn x.length).choose owner opponent)) ↔
          (boardGame cells W owner opponent first).CanWin (first == .owner) k (x ++ [a])) :=
      fun a ha hax => by
        have hlen : cells.card ≤ (x ++ [a]).length + k := by
          rw [List.length_append, List.length_singleton]
          omega
        have := ih (x ++ [a]) ((hnext hx).2 ⟨ha, hax⟩) hlen
        rwa [List.length_append, List.length_singleton, Side.turn_succ,
          Board.ofHistory_append_singleton _ _ hax, choose_turn] at this
    have hturn := turn_boardGame_iff (cells := cells) (W := W) (owner := owner)
      (opponent := opponent) (first := first) x
    simp only [PerfectInfoGame.CanWin, hO, false_implies, true_and, not_false_eq_true,
      forall_const]
    cases hrole : first.turn x.length with
    | owner =>
      rw [ite_eq_left (hturn.2 hrole), boardWins_owner_iff hfree]
      constructor
      · rintro ⟨a, ha, hfa, hw⟩
        have hax := Board.ofHistory_eq_none_iff.1 hfa
        refine ⟨a, (hnext hx).2 ⟨ha, hax⟩, (hstep a ha hax).1 ?_⟩
        simpa only [hrole, Side.other, Side.choose] using hw
      · rintro ⟨a, hm, hw⟩
        obtain ⟨ha, hax⟩ := (hnext hx).1 hm
        refine ⟨a, ha, Board.ofHistory_eq_none_iff.2 hax, ?_⟩
        have := (hstep a ha hax).2 hw
        simpa only [hrole, Side.other, Side.choose] using this
    | opponent =>
      rw [ite_eq_right (fun h => by simp [hturn.1 h] at hrole), boardWins_opponent_iff hfree]
      constructor
      · intro hw a hm
        obtain ⟨ha, hax⟩ := (hnext hx).1 hm
        refine (hstep a ha hax).1 ?_
        simpa only [hrole, Side.other, Side.choose] using
          hw a ha (Board.ofHistory_eq_none_iff.2 hax)
      · intro hw a ha hfa
        have hax := Board.ofHistory_eq_none_iff.1 hfa
        have := (hstep a ha hax).2 (hw a ((hnext hx).2 ⟨ha, hax⟩))
        simpa only [hrole, Side.other, Side.choose] using this

/-- `owner` can force a win from the empty board iff they have a winning strategy in `boardGame`. -/
theorem boardWins_iff_exists_isWinning [DecidablePred W] (first : Side) :
    BoardWins cells W owner opponent first (fun _ => none) ↔
      ∃ σ : (boardGame cells W owner opponent first).Strategy (first == .owner), σ.IsWinning := by
  rw [boardGame, exists_isWinning_iff_canWin, ← boardGame,
    ← boardWins_iff_canWin first _ [] (boardGame cells W owner opponent first).nil_mem (by simp)]
  simp [Side.turn, Board.ofHistory_nil]

end BoardLevel

/-! ### Position-level backward induction over `(F, M)` -/

section Positions

variable {C : Type*} [DecidableEq C]

/-- `OwnerWinsAt W p F M`: `owner` can force a final claimed set satisfying `W` from the position
with free cells `F` and `owner`'s claimed cells `M`, with side `p` to move. -/
inductive OwnerWinsAt (W : Finset C → Prop) : Side → Finset C → Finset C → Prop
  /-- When no cell is free, `owner` wins iff `W M` holds. -/
  | done {p : Side} {F M : Finset C} : F = ∅ → W M → OwnerWinsAt W p F M
  /-- `owner` claims a free cell after which they can still force a win. -/
  | owner {F M : Finset C} (x : C) :
      x ∈ F → OwnerWinsAt W .opponent (F.erase x) (insert x M) → OwnerWinsAt W .owner F M
  /-- Whichever free cell `opponent` claims, `owner` can still force a win. -/
  | opponent {F M : Finset C} :
      F.Nonempty → (∀ x ∈ F, OwnerWinsAt W .owner (F.erase x) M) → OwnerWinsAt W .opponent F M

/-- `OpponentWinsAt W p F M`: `opponent` can force a final `owner`-claimed set satisfying `W` from
the position with free cells `F` and `owner`'s claimed cells `M`, with side `p` to move. -/
inductive OpponentWinsAt (W : Finset C → Prop) : Side → Finset C → Finset C → Prop
  /-- When no cell is free, `opponent` wins iff `W M` holds. -/
  | done {p : Side} {F M : Finset C} : F = ∅ → W M → OpponentWinsAt W p F M
  /-- Whichever free cell `owner` claims, `opponent` can still force a win. -/
  | owner {F M : Finset C} :
      F.Nonempty → (∀ x ∈ F, OpponentWinsAt W .opponent (F.erase x) (insert x M)) →
        OpponentWinsAt W .owner F M
  /-- `opponent` claims a free cell after which they can still force a win. -/
  | opponent {F M : Finset C} (x : C) :
      x ∈ F → OpponentWinsAt W .owner (F.erase x) M → OpponentWinsAt W .opponent F M

/-! ### Boards as positions -/

section Boards

variable {P : Type*} {cells : Finset C}

/-- The free cells of a board. -/
@[expose] def freeCells (cells : Finset C) (B : Board P C) : Finset C :=
  cells.filter fun x => B x = none

/-- The cells of a board claimed by the player `r`. -/
@[expose] def claimedCells [DecidableEq P] (cells : Finset C) (r : P) (B : Board P C) :
    Finset C :=
  cells.filter fun x => B x = some r

omit [DecidableEq C] in
theorem mem_freeCells {B : Board P C} {x : C} :
    x ∈ freeCells cells B ↔ x ∈ cells ∧ B x = none :=
  Finset.mem_filter

omit [DecidableEq C] in
theorem mem_claimedCells [DecidableEq P] {r : P} {B : Board P C} {x : C} :
    x ∈ claimedCells cells r B ↔ x ∈ cells ∧ B x = some r :=
  Finset.mem_filter

omit [DecidableEq C] in
theorem disjoint_freeCells_claimedCells [DecidableEq P] (r : P) (B : Board P C) :
    Disjoint (freeCells cells B) (claimedCells cells r B) :=
  Finset.disjoint_left.2 fun _ h₁ h₂ => by
    simp_all [mem_freeCells, mem_claimedCells]

omit [DecidableEq C] in
/-- The free cells depend only on the board's cells of the game. -/
theorem freeCells_congr {B B' : Board P C} (h : ∀ x ∈ cells, B x = B' x) :
    freeCells cells B = freeCells cells B' :=
  Finset.filter_congr fun x hx => by rw [h x hx]

omit [DecidableEq C] in
/-- A player's claimed cells depend only on the board's cells of the game. -/
theorem claimedCells_congr [DecidableEq P] {r : P} {B B' : Board P C}
    (h : ∀ x ∈ cells, B x = B' x) :
    claimedCells cells r B = claimedCells cells r B' :=
  Finset.filter_congr fun x hx => by rw [h x hx]

/-- Claiming a cell removes it from the free cells. -/
theorem freeCells_claim (B : Board P C) (x : C) (r : P) :
    freeCells cells (B.claim x r) = (freeCells cells B).erase x := by
  ext y
  by_cases hy : y = x <;>
    simp [freeCells, Board.claim, Finset.mem_filter, Function.update_apply, hy]

/-- Claiming a cell of the game adds it to that player's claimed cells. -/
theorem claimedCells_claim_self [DecidableEq P] {r : P} {B : Board P C} {x : C} (hx : x ∈ cells) :
    claimedCells cells r (B.claim x r) = insert x (claimedCells cells r B) := by
  ext y
  by_cases hy : y = x
  · subst hy
    rw [claimedCells, Finset.mem_filter, Board.claim, Function.update_self]
    simp [hx]
  · simp [claimedCells, Board.claim, Finset.mem_filter, Function.update_apply, hy]

/-- A free cell claimed by a different player leaves `r`'s claimed cells unchanged. -/
theorem claimedCells_claim_ne [DecidableEq P] {r r' : P} (hne : r' ≠ r) {B : Board P C} {x : C}
    (hx : B x = none) :
    claimedCells cells r (B.claim x r') = claimedCells cells r B := by
  ext y
  by_cases hy : y = x
  · subst hy
    rw [claimedCells, claimedCells, Finset.mem_filter, Finset.mem_filter, Board.claim,
      Function.update_self, hx]
    simp [hne]
  · simp [claimedCells, Board.claim, Finset.mem_filter, Function.update_apply, hy]

/-- Every cell claimed by `owner` lies in `cells`. -/
private def OwnerIn (cells : Finset C) (owner : P) (B : Board P C) : Prop :=
  ∀ x, B x = some owner → x ∈ cells

private theorem OwnerIn.claim {owner r : P} {B : Board P C} (hB : OwnerIn cells owner B) {x : C}
    (hr : r = owner → x ∈ cells) : OwnerIn cells owner (B.claim x r) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx
    exact hr (by simpa [Board.claim] using hy)
  · exact hB y (by simpa [Board.claim, Function.update_apply, hyx] using hy)

private theorem boardWins_iff_ownerWinsAt_board [DecidableEq P] {W : Board P C → Prop}
    {W' : Finset C → Prop} {owner opponent : P} (hne : opponent ≠ owner)
    (hW : ∀ B, OwnerIn cells owner B → (W B ↔ W' (claimedCells cells owner B)))
    {p : Side} {B : Board P C} (hB : OwnerIn cells owner B) :
    BoardWins cells W owner opponent p B ↔
      OwnerWinsAt W' p (freeCells cells B) (claimedCells cells owner B) := by
  constructor
  · intro h
    induction h with
    | done hF hWB =>
      exact .done (Finset.filter_false_of_mem fun x hx => hF x hx) ((hW _ hB).1 hWB)
    | owner x hc hx _ ih =>
      refine .owner x (Finset.mem_filter.2 ⟨hc, hx⟩) ?_
      rw [← freeCells_claim, ← claimedCells_claim_self hc]
      exact ih (hB.claim fun _ => hc)
    | opponent hne' _ ih =>
      obtain ⟨x, hc, hx⟩ := hne'
      refine .opponent ⟨x, Finset.mem_filter.2 ⟨hc, hx⟩⟩ fun y hy => ?_
      obtain ⟨hyc, hy⟩ := Finset.mem_filter.1 hy
      rw [← freeCells_claim _ _ opponent, ← claimedCells_claim_ne hne hy]
      exact ih y hyc hy (hB.claim fun h => absurd h hne)
  · suffices ∀ F M, OwnerWinsAt W' p F M → ∀ B, OwnerIn cells owner B → F = freeCells cells B →
        M = claimedCells cells owner B → BoardWins cells W owner opponent p B from
      fun h => this _ _ h B hB rfl rfl
    intro F M h
    induction h with
    | done hF hWM =>
      rintro B hB rfl rfl
      refine .done (fun x hc hx => ?_) ((hW _ hB).2 hWM)
      have : x ∈ freeCells cells B := Finset.mem_filter.2 ⟨hc, hx⟩
      simp [hF] at this
    | owner x hx _ ih =>
      rintro B hB rfl rfl
      obtain ⟨hc, hx⟩ := Finset.mem_filter.1 hx
      exact .owner x hc hx (ih _ (hB.claim fun _ => hc) (freeCells_claim _ _ _).symm
        (claimedCells_claim_self hc).symm)
    | opponent hne' _ ih =>
      rintro B hB rfl rfl
      obtain ⟨x, hx⟩ := hne'
      obtain ⟨hc, hx⟩ := Finset.mem_filter.1 hx
      refine .opponent ⟨x, hc, hx⟩ fun y hyc hy => ?_
      exact ih y (Finset.mem_filter.2 ⟨hyc, hy⟩) _ (hB.claim fun h => absurd h hne)
        (freeCells_claim _ _ _).symm (claimedCells_claim_ne hne hy).symm

/-- From the empty board, board-level and position-level backward induction agree whenever the
board winning rule depends only on `owner`'s claimed cells. -/
theorem boardWins_iff_ownerWinsAt [DecidableEq P] {W : Board P C → Prop} {W' : Finset C → Prop}
    {owner opponent : P} (hne : opponent ≠ owner)
    (hW : ∀ B, (∀ x, B x = some owner → x ∈ cells) → (W B ↔ W' (claimedCells cells owner B)))
    {p : Side} :
    BoardWins cells W owner opponent p (fun _ => none) ↔ OwnerWinsAt W' p cells ∅ := by
  rw [boardWins_iff_ownerWinsAt_board hne hW nofun]
  have hF : freeCells cells (fun _ : C => (none : Option P)) = cells := by simp [freeCells]
  have hM : claimedCells cells owner (fun _ : C => (none : Option P)) = ∅ := by
    simp [claimedCells]
  rw [hF, hM]

end Boards

/-! ### Determinacy -/

section Determinacy

variable {W : Finset C → Prop}

/-- When no cell is free, `owner` wins iff `W M` holds. -/
theorem ownerWinsAt_empty_iff {p : Side} {M : Finset C} :
    OwnerWinsAt W p ∅ M ↔ W M := by
  refine ⟨fun h => ?_, .done rfl⟩
  cases h with
  | done _ hW => exact hW
  | owner x hx _ => simp at hx
  | opponent hne _ => simp at hne

/-- When no cell is free, `opponent` wins iff `W M` holds. -/
theorem opponentWinsAt_empty_iff {p : Side} {M : Finset C} :
    OpponentWinsAt W p ∅ M ↔ W M := by
  refine ⟨fun h => ?_, .done rfl⟩
  cases h with
  | done _ hW => exact hW
  | owner hne _ => simp at hne
  | opponent x hx _ => simp at hx

/-- `owner` and `opponent` cannot both force opposite terminal outcomes. -/
theorem OpponentWinsAt.not_ownerWinsAt {p : Side} {F M : Finset C}
    (hO : OpponentWinsAt (fun S => ¬ W S) p F M) : ¬ OwnerWinsAt W p F M := by
  induction hO with
  | done hF hM =>
    rw [hF, ownerWinsAt_empty_iff]
    exact hM
  | owner hne _ ih =>
    intro hA
    cases hA with
    | done hF _ => simp [hF] at hne
    | owner x hx h => exact ih x hx h
  | opponent x hx _ ih =>
    intro hA
    cases hA with
    | done hF _ => simp [hF] at hx
    | opponent _ h => exact ih (h x hx)

private theorem ownerWinsAt_or_opponentWinsAt (W : Finset C → Prop) :
    ∀ (n : ℕ) (p : Side) (F M : Finset C), F.card = n →
      OwnerWinsAt W p F M ∨ OpponentWinsAt (fun S => ¬ W S) p F M := by
  intro n
  induction n with
  | zero =>
    intro p F M hF
    rw [Finset.card_eq_zero] at hF
    by_cases h : W M
    · exact Or.inl (.done hF h)
    · exact Or.inr (.done hF h)
  | succ n ih =>
    intro p F M hF
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    have hcard : ∀ x ∈ F, (F.erase x).card = n := fun x hx => by
      rw [Finset.card_erase_of_mem hx]
      omega
    cases p with
    | owner =>
      by_cases h : ∃ x ∈ F, OwnerWinsAt W .opponent (F.erase x) (insert x M)
      · obtain ⟨x, hx, hw⟩ := h
        exact Or.inl (.owner x hx hw)
      · push Not at h
        exact Or.inr (.owner hne fun x hx =>
          (ih .opponent _ _ (hcard x hx)).resolve_left (h x hx))
    | opponent =>
      by_cases h : ∃ x ∈ F, OpponentWinsAt (fun S => ¬ W S) .owner (F.erase x) M
      · obtain ⟨x, hx, hw⟩ := h
        exact Or.inr (.opponent x hx hw)
      · push Not at h
        exact Or.inl (.opponent hne fun x hx =>
          (ih .owner _ _ (hcard x hx)).resolve_right (h x hx))

/-- **Determinacy**: `owner` cannot force `W` iff `opponent` can force `¬ W`. -/
theorem not_ownerWinsAt_iff {p : Side} {F M : Finset C} :
    ¬ OwnerWinsAt W p F M ↔ OpponentWinsAt (fun S => ¬ W S) p F M :=
  ⟨fun h => (ownerWinsAt_or_opponentWinsAt W _ p F M rfl).resolve_left h,
    OpponentWinsAt.not_ownerWinsAt⟩

/-- **Determinacy** for `opponent`: `opponent` cannot force `W` iff `owner` can force `¬ W`. -/
theorem not_opponentWinsAt_iff {p : Side} {F M : Finset C} :
    ¬ OpponentWinsAt W p F M ↔ OwnerWinsAt (fun S => ¬ W S) p F M := by
  have h : (fun S => ¬ ¬ W S) = W := funext fun S => propext not_not
  rw [← not_iff_not, not_not, not_ownerWinsAt_iff, h]

end Determinacy

/-! ### Transfer and renaming -/

section TransferAndRename

variable {W₁ W₂ : Finset C → Prop} {S S' : Finset C}

/-- **Only the final positions matter**, for `owner`: if every final subset `N ⊆ M ∪ F` that wins
under `W₁` with extra cells `S` also wins under `W₂` with extra cells `S'`, then `owner`'s win
transfers. -/
theorem OwnerWinsAt.transfer {p : Side} {F M : Finset C}
    (h : ∀ N ⊆ M ∪ F, W₁ (N ∪ S) → W₂ (N ∪ S'))
    (hw : OwnerWinsAt W₁ p F (M ∪ S)) : OwnerWinsAt W₂ p F (M ∪ S') := by
  generalize hM : M ∪ S = M₀ at hw
  induction hw generalizing M with
  | done hF hW =>
    subst hM
    exact .done hF (h M Finset.subset_union_left hW)
  | @owner F _ x hx _ ih =>
    subst hM
    have := ih (M := insert x M) (fun N hN => h N (hN.trans ?_)) (by simp [Finset.insert_union])
    · exact .owner x hx (by simpa [Finset.insert_union] using this)
    · intro y hy
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hy ⊢
      rcases hy with (rfl | hy) | ⟨-, hy⟩ <;> simp_all
  | @opponent F _ hne _ ih =>
    subst hM
    exact .opponent hne fun x hx => ih x hx (fun N hN => h N (hN.trans
      (Finset.union_subset_union_right (Finset.erase_subset _ _)))) rfl

/-- **Only the final positions matter**, for `opponent`. -/
theorem OpponentWinsAt.transfer {p : Side} {F M : Finset C}
    (h : ∀ N ⊆ M ∪ F, W₁ (N ∪ S) → W₂ (N ∪ S'))
    (hw : OpponentWinsAt W₁ p F (M ∪ S)) : OpponentWinsAt W₂ p F (M ∪ S') := by
  refine not_opponentWinsAt_iff.not_left.1 fun h₂ => (not_opponentWinsAt_iff.2 ?_) hw
  exact OwnerWinsAt.transfer (fun N hN hW₂ hW₁ => hW₂ (h N hN hW₁)) h₂

/-- Monotonicity of `OwnerWinsAt` in the winning predicate. -/
theorem OwnerWinsAt.of_win (h : ∀ M, W₁ M → W₂ M) {p : Side} {F M : Finset C}
    (hw : OwnerWinsAt W₁ p F M) : OwnerWinsAt W₂ p F M := by
  have := OwnerWinsAt.transfer (S := ∅) (S' := ∅) (M := M)
    (fun N _ hN => by simpa using h N (by simpa using hN)) (by simpa using hw)
  simpa using this

/-- Monotonicity of `OpponentWinsAt` in the winning predicate. -/
theorem OpponentWinsAt.of_win (h : ∀ M, W₁ M → W₂ M) {p : Side} {F M : Finset C}
    (hw : OpponentWinsAt W₁ p F M) : OpponentWinsAt W₂ p F M := by
  have := OpponentWinsAt.transfer (S := ∅) (S' := ∅) (M := M)
    (fun N _ hN => by simpa using h N (by simpa using hN)) (by simpa using hw)
  simpa using this

/-- **Renaming cells** along an embedding `e` preserves `OwnerWinsAt`. -/
theorem ownerWinsAt_map_iff {C' : Type*} [DecidableEq C'] (e : C ↪ C')
    {W : Finset C → Prop} {W' : Finset C' → Prop} (hW : ∀ M, W' (M.map e) ↔ W M)
    {p : Side} {F M : Finset C} :
    OwnerWinsAt W' p (F.map e) (M.map e) ↔ OwnerWinsAt W p F M := by
  constructor
  · generalize hF : F.map e = F' at *
    generalize hM : M.map e = M' at *
    intro h
    induction h generalizing F M with
    | done hF' hWM =>
      subst hF hM
      exact .done (Finset.map_eq_empty.1 hF') ((hW M).1 hWM)
    | owner x hx _ ih =>
      subst hF hM
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact .owner y hy (ih (Finset.map_erase _ _ _) (Finset.map_insert _ _ _))
    | opponent hne _ ih =>
      subst hF hM
      refine .opponent (Finset.map_nonempty.1 hne) fun y hy => ?_
      exact ih (e y) (Finset.mem_map_of_mem _ hy) (Finset.map_erase _ _ _) rfl
  · intro h
    induction h with
    | done hF hWM => exact .done (by simp [hF]) ((hW _).2 hWM)
    | owner x hx _ ih =>
      refine .owner (e x) (Finset.mem_map_of_mem _ hx) ?_
      rwa [← Finset.map_erase, ← Finset.map_insert]
    | opponent hne _ ih =>
      refine .opponent hne.map fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      rw [← Finset.map_erase]
      exact ih y hy

/-- **Renaming cells** along an embedding `e` preserves `OpponentWinsAt`. -/
theorem opponentWinsAt_map_iff {C' : Type*} [DecidableEq C'] (e : C ↪ C')
    {W : Finset C → Prop} {W' : Finset C' → Prop} (hW : ∀ M, W' (M.map e) ↔ W M)
    {p : Side} {F M : Finset C} :
    OpponentWinsAt W' p (F.map e) (M.map e) ↔ OpponentWinsAt W p F M := by
  rw [← not_iff_not, not_opponentWinsAt_iff, not_opponentWinsAt_iff]
  exact ownerWinsAt_map_iff e fun M => not_congr (hW M)

end TransferAndRename

end Positions

end Cslib.GameTheory.Positional
