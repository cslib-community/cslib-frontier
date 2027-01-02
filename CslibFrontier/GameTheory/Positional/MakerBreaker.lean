/-
Copyright (c) 2027 Peter Selinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.Positions
import CslibFrontier.GameTheory.Positional.Strategies

/-!
# Maker-Breaker positional games

In a Maker-Breaker game on a set of cells with given *winning sets* `W j`, the two players,
*Maker* and *Breaker*, alternately claim a free cell until every cell is claimed. Maker wins
(`Cslib.GameTheory.Positional.MakerWon`) when Maker has claimed all cells of at least one winning
set, and Breaker wins otherwise. Either player may move first.

This module instantiates the shared positional-game layer
(`Cslib.GameTheory.Positional.Positions` and `Cslib.GameTheory.Positional.Strategies`) for
Maker-Breaker rules:

* `Cslib.GameTheory.Positional.MakerWins` and `Cslib.GameTheory.Positional.makerBreakerGame` give
  board-level backward induction and the perfect-information game.
* `Cslib.GameTheory.Positional.MakerWinsAt` and `Cslib.GameTheory.Positional.BreakerWinsAt` give
  position-level backward induction over `(F, M)` (free cells `F` and Maker's claimed cells `M`),
  with determinacy (`not_makerWinsAt_iff`), transfer, cell renaming, pairing (`of_pair`), switch
  domination (`of_dominated`), invariants (`of_invariant`), monotonicity, first-player advantage
  (`MakerWinsAt.of_breaker_turn`), and greedy one- and two-threat endgame rules (`of_one`,
  `of_two`).

Boundary cases: on a board without cells Maker wins iff some winning set is empty, and an empty
winning set makes Maker win every play.

## Main definitions

* `Cslib.GameTheory.Positional.MakerBreakerRole`: Maker and Breaker.
* `Cslib.GameTheory.Positional.MakerWon`: Maker has claimed all cells of a winning set.
* `Cslib.GameTheory.Positional.MakerWins`: Maker can force a win from a board.
* `Cslib.GameTheory.Positional.makerBreakerGame`: the Maker-Breaker game as a game of perfect
  information.
* `Cslib.GameTheory.Positional.MakerWinsAt`, `Cslib.GameTheory.Positional.BreakerWinsAt`: Maker,
  respectively Breaker, can force a win from a position `(F, M)`.

## Main results

* `Cslib.GameTheory.Positional.makerWins_iff_exists_isWinning`: Maker can force a win from the
  empty board iff Maker has a winning strategy in `makerBreakerGame`.
* `Cslib.GameTheory.Positional.makerWins_iff_makerWinsAt`: board-level and position-level backward
  induction agree from the empty board.
* `Cslib.GameTheory.Positional.not_makerWinsAt_iff`: Maker-Breaker games are determined.
* `Cslib.GameTheory.Positional.MakerWinsAt.of_pair`,
  `Cslib.GameTheory.Positional.BreakerWinsAt.of_pair`: pairing strategies.
* `Cslib.GameTheory.Positional.MakerWinsAt.of_dominated`,
  `Cslib.GameTheory.Positional.MakerWinsAt.of_dominated_claim`,
  `Cslib.GameTheory.Positional.BreakerWinsAt.of_dominated`: switch domination.
* `Cslib.GameTheory.Positional.MakerWinsAt.of_breaker_turn`: first-player advantage for Maker.
* `Cslib.GameTheory.Positional.MakerWinsAt.of_won`,
  `Cslib.GameTheory.Positional.MakerWinsAt.of_one`,
  `Cslib.GameTheory.Positional.MakerWinsAt.of_two`: Maker's greedy endgame rules.
-/

public section

namespace Cslib.GameTheory.Positional

/-- The two players of a Maker-Breaker game. -/
inductive MakerBreakerRole
  | maker
  | breaker
  deriving DecidableEq

/-- The other player. -/
@[expose] def MakerBreakerRole.other : MakerBreakerRole → MakerBreakerRole
  | .maker => .breaker
  | .breaker => .maker

/-- The player to move after `n` moves when `first` moves first. -/
@[expose] def MakerBreakerRole.turn (first : MakerBreakerRole) (n : ℕ) : MakerBreakerRole :=
  if Even n then first else first.other

/-- Map Maker-Breaker roles onto the generic positional-game sides (`maker ↦ owner`,
`breaker ↦ opponent`). -/
@[expose] def MakerBreakerRole.toSide : MakerBreakerRole → Side
  | .maker => .owner
  | .breaker => .opponent

@[simp] theorem MakerBreakerRole.other_other (p : MakerBreakerRole) : p.other.other = p := by
  cases p <;> rfl

theorem MakerBreakerRole.turn_succ (first : MakerBreakerRole) (n : ℕ) :
    first.turn (n + 1) = (first.turn n).other := by
  by_cases h : Even n <;> simp [MakerBreakerRole.turn, h, Nat.even_add_one]

@[simp] theorem MakerBreakerRole.toSide_other (p : MakerBreakerRole) :
    p.other.toSide = p.toSide.other := by
  cases p <;> rfl

variable {C J : Type*} [DecidableEq C]

/-- Maker has won on the board `B` when Maker has claimed all cells of some winning set. -/
@[expose] def MakerWon (W : J → Finset C) (B : Board MakerBreakerRole C) : Prop :=
  ∃ j, ∀ x ∈ W j, B x = some .maker

instance [Fintype J] (W : J → Finset C) (B : Board MakerBreakerRole C) :
    Decidable (MakerWon W B) := by
  unfold MakerWon
  infer_instance

/-- `MakerWins cells W p B`: Maker can force a win from board `B` with player `p` to move. -/
@[expose] def MakerWins (cells : Finset C) (W : J → Finset C) (p : MakerBreakerRole)
    (B : Board MakerBreakerRole C) : Prop :=
  BoardWins cells (MakerWon W) .maker .breaker p.toSide B

/-- The Maker-Breaker game as a game of perfect information, with `first` moving first. -/
@[expose] def makerBreakerGame [Fintype J] (cells : Finset C) (W : J → Finset C)
    (first : MakerBreakerRole) : PerfectInfoGame C :=
  game cells first first.other fun B => decide (MakerWon W B) == (first == .maker)

/-- `MakerWinsAt W p F M`: Maker can force a win from free cells `F` and Maker's cells `M`, with
player `p` to move. -/
@[expose] def MakerWinsAt (W : J → Finset C) (p : MakerBreakerRole) (F M : Finset C) : Prop :=
  OwnerWinsAt (fun S => ∃ j, W j ⊆ S) p.toSide F M

/-- `BreakerWinsAt W p F M`: Breaker can force a win from free cells `F` and Maker's cells `M`,
with player `p` to move. -/
@[expose] def BreakerWinsAt (W : J → Finset C) (p : MakerBreakerRole) (F M : Finset C) : Prop :=
  OpponentWinsAt (fun S => ∀ j, ¬ W j ⊆ S) p.toSide F M

variable {cells : Finset C} {W : J → Finset C} {B : Board MakerBreakerRole C}

/-- On a full board, Maker wins iff `MakerWon W B` holds. -/
theorem makerWins_iff_of_full {p : MakerBreakerRole} (hB : ∀ x ∈ cells, B x ≠ none) :
    MakerWins cells W p B ↔ MakerWon W B :=
  boardWins_iff_of_full hB

/-- Maker, to move on a board with a free cell, wins iff some free claim keeps a forced win. -/
theorem makerWins_maker_iff (hB : ∃ x ∈ cells, B x = none) :
    MakerWins cells W .maker B ↔
      ∃ x ∈ cells, B x = none ∧ MakerWins cells W .breaker (B.claim x .maker) :=
  boardWins_owner_iff hB

/-- Breaker, to move on a board with a free cell, loses iff every free claim leaves Maker a win. -/
theorem makerWins_breaker_iff (hB : ∃ x ∈ cells, B x = none) :
    MakerWins cells W .breaker B ↔
      ∀ x ∈ cells, B x = none → MakerWins cells W .maker (B.claim x .breaker) :=
  boardWins_opponent_iff hB

private theorem makerBreakerGame_eq_boardGame [Fintype J] (first : MakerBreakerRole) :
    makerBreakerGame cells W first = boardGame cells (MakerWon W) .maker .breaker first.toSide := by
  cases first <;> rfl

private theorem first_beq_maker (first : MakerBreakerRole) :
    (first == .maker) = (first.toSide == .owner) := by
  cases first <;> rfl

/-- Maker can force a win from the empty board iff Maker has a winning strategy in
`makerBreakerGame`. -/
theorem makerWins_iff_exists_isWinning [Fintype J] (first : MakerBreakerRole) :
    MakerWins cells W first (fun _ => none) ↔
      ∃ σ : (makerBreakerGame cells W first).Strategy (first == .maker), σ.IsWinning := by
  rw [makerWins_iff_exists_isWinning_aux]
where
  makerWins_iff_exists_isWinning_aux :
      MakerWins cells W first (fun _ => none) ↔
        ∃ σ : (makerBreakerGame cells W first).Strategy (first == .maker), σ.IsWinning := by
    rw [makerBreakerGame_eq_boardGame, first_beq_maker]
    exact boardWins_iff_exists_isWinning first.toSide

/-- Board-level and position-level backward induction agree from the empty board. -/
theorem makerWins_iff_makerWinsAt {p : MakerBreakerRole} :
    MakerWins cells W p (fun _ => none) ↔ MakerWinsAt W p cells ∅ := by
  refine boardWins_iff_ownerWinsAt (by decide) (fun B hB => ?_)
  simp only [MakerWon, claimedCells, Finset.subset_iff, Finset.mem_filter]
  exact exists_congr fun j => ⟨fun h x hx => ⟨hB x (h x hx), h x hx⟩, fun h x hx => (h hx).2⟩

/-- When no cell is free, Maker wins iff Maker holds a winning set. -/
theorem makerWinsAt_empty_iff {p : MakerBreakerRole} {M : Finset C} :
    MakerWinsAt W p ∅ M ↔ ∃ j, W j ⊆ M :=
  ownerWinsAt_empty_iff

/-- When no cell is free, Breaker wins iff Maker holds no winning set. -/
theorem breakerWinsAt_empty_iff {p : MakerBreakerRole} {M : Finset C} :
    BreakerWinsAt W p ∅ M ↔ ∀ j, ¬ W j ⊆ M :=
  opponentWinsAt_empty_iff

/-- Maker-Breaker games are determined: Maker cannot force a win iff Breaker can. -/
theorem not_makerWinsAt_iff {p : MakerBreakerRole} {F M : Finset C} :
    ¬ MakerWinsAt W p F M ↔ BreakerWinsAt W p F M := by
  have h : (fun S : Finset C => ¬ ∃ j, W j ⊆ S) = fun S => ∀ j, ¬ W j ⊆ S :=
    funext fun _ => propext not_exists
  exact (not_ownerWinsAt_iff (W := fun S => ∃ j, W j ⊆ S)).trans (by rw [h]; rfl)

/-- Transfer for Maker across winning-set families and extra claimed cells. -/
theorem MakerWinsAt.transfer {J' : Type*} {W' : J' → Finset C} {S S' : Finset C}
    {p : MakerBreakerRole} {F M : Finset C}
    (h : ∀ N ⊆ M ∪ F, (∃ j, W j ⊆ N ∪ S) → ∃ j', W' j' ⊆ N ∪ S')
    (hw : MakerWinsAt W p F (M ∪ S)) : MakerWinsAt W' p F (M ∪ S') :=
  OwnerWinsAt.transfer h hw

/-- Transfer for Breaker across winning-set families and extra claimed cells. -/
theorem BreakerWinsAt.transfer {J' : Type*} {W' : J' → Finset C} {S S' : Finset C}
    {p : MakerBreakerRole} {F M : Finset C}
    (h : ∀ N ⊆ M ∪ F, (∀ j, ¬ W j ⊆ N ∪ S) → ∀ j', ¬ W' j' ⊆ N ∪ S')
    (hw : BreakerWinsAt W p F (M ∪ S)) : BreakerWinsAt W' p F (M ∪ S') :=
  OpponentWinsAt.transfer h hw

/-- Renaming cells along an embedding preserves Maker's win. -/
theorem makerWinsAt_map_iff {C' : Type*} [DecidableEq C'] (e : C ↪ C') (W : J → Finset C)
    {p : MakerBreakerRole} {F M : Finset C} :
    MakerWinsAt (fun j => (W j).map e) p (F.map e) (M.map e) ↔ MakerWinsAt W p F M :=
  ownerWinsAt_map_iff e fun _ => exists_congr fun _ => Finset.map_subset_map

/-- Renaming cells along an embedding preserves Breaker's win. -/
theorem breakerWinsAt_map_iff {C' : Type*} [DecidableEq C'] (e : C ↪ C') (W : J → Finset C)
    {p : MakerBreakerRole} {F M : Finset C} :
    BreakerWinsAt (fun j => (W j).map e) p (F.map e) (M.map e) ↔ BreakerWinsAt W p F M :=
  opponentWinsAt_map_iff e fun _ => forall_congr' fun _ => not_congr Finset.map_subset_map

/-- Pairing strategy for Maker: Maker may assume `{u, v}` played (`u` for Maker, `v` for Breaker)
whenever holding `v` instead of `u` preserves Maker's win. -/
theorem MakerWinsAt.of_pair {u v : C} (huv : u ≠ v) {p : MakerBreakerRole} {F M : Finset C}
    (hu : u ∉ F) (hv : v ∉ F)
    (hdom : ∀ N ⊆ M ∪ F, (∃ j, W j ⊆ insert u N) → ∃ j, W j ⊆ insert v N)
    (hw : MakerWinsAt W p F (insert u M)) : MakerWinsAt W p (insert u (insert v F)) M :=
  OwnerWinsAt.of_pair huv hu hv hdom hw

/-- Pairing strategy for Breaker: Breaker may assume `{u, v}` played (`u` for Maker, `v` for
Breaker) whenever Maker holding `v` instead of `u` preserves Breaker's win. -/
theorem BreakerWinsAt.of_pair {u v : C} (huv : u ≠ v) {p : MakerBreakerRole} {F M : Finset C}
    (hu : u ∉ F) (hv : v ∉ F)
    (hdom : ∀ N ⊆ M ∪ F, (∀ j, ¬ W j ⊆ insert u N) → ∀ j, ¬ W j ⊆ insert v N)
    (hw : BreakerWinsAt W p F (insert u M)) : BreakerWinsAt W p (insert u (insert v F)) M :=
  OpponentWinsAt.of_pair huv hu hv hdom hw

/-- Switch domination for Maker after Breaker's move: if every winning set containing `b` also
contains `a`, and Maker wins after Breaker claims `a`, then Maker also wins after Breaker claims
`b`. -/
theorem MakerWinsAt.of_dominated {a b : C} (hba : ∀ j, b ∈ W j → a ∈ W j) {p : MakerBreakerRole}
    {F M : Finset C} (ha : a ∈ F) (hb : b ∈ F) (haM : a ∉ M)
    (h : MakerWinsAt W p (F.erase a) M) : MakerWinsAt W p (F.erase b) M := by
  refine OwnerWinsAt.of_swap ha hb (fun N hN ⟨j, hj⟩ => ⟨j, ?_⟩) h
  have haN : a ∉ N.map (Equiv.swap a b).toEmbedding := by
    simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
    exact fun hbN => (Finset.mem_erase.1 (hN hbN)).1 rfl
  have haj : a ∉ W j := fun haW => (Finset.mem_union.1 (hj haW)).elim haN haM
  have hbj : b ∉ W j := fun hbW => haj (hba j hbW)
  intro x hx
  have hxa : x ≠ a := fun e => haj (e ▸ hx)
  have hxb : x ≠ b := fun e => hbj (e ▸ hx)
  rcases Finset.mem_union.1 (hj hx) with hxN | hxM
  · simp only [Finset.mem_map_equiv, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne hxa hxb] at hxN
    exact Finset.mem_union_left _ hxN
  · exact Finset.mem_union_right _ hxM

/-- Switch domination for Maker's own move: if every winning set containing `a` also contains `b`,
and Maker wins after claiming `a`, then Maker also wins after claiming `b`. -/
theorem MakerWinsAt.of_dominated_claim {a b : C} (hab : ∀ j, a ∈ W j → b ∈ W j)
    {p : MakerBreakerRole} {F M : Finset C} (ha : a ∈ F) (hb : b ∈ F) (hbM : b ∉ M)
    (h : MakerWinsAt W p (F.erase a) (insert a M)) :
    MakerWinsAt W p (F.erase b) (insert b M) := by
  by_cases hab' : a = b
  · subst hab'; exact h
  refine OwnerWinsAt.of_swap_claim ha hb (fun N _ ⟨j, hj⟩ => ⟨j, fun x hx => ?_⟩) h
  by_cases hxb : x = b
  · exact Finset.mem_union_right _ (hxb ▸ Finset.mem_insert_self b M)
  · by_cases hxa : x = a
    · subst hxa
      have hbW : b ∈ W j := hab j hx
      rcases Finset.mem_union.1 (hj hbW) with hbN | hbM'
      · simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right] at hbN
        exact Finset.mem_union_left _ hbN
      · rcases Finset.mem_insert.1 hbM' with e | hbM''
        · exact absurd e.symm hab'
        · exact absurd hbM'' hbM
    · rcases Finset.mem_union.1 (hj hx) with hxN | hxM
      · simp only [Finset.mem_map_equiv, Equiv.symm_swap,
          Equiv.swap_apply_of_ne_of_ne hxa hxb] at hxN
        exact Finset.mem_union_left _ hxN
      · rcases Finset.mem_insert.1 hxM with e | hxM'
        · exact absurd e hxa
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hxM')

/-- Switch domination for Breaker: if every winning set containing `a` also contains `b`, and
Breaker wins after claiming `a`, then Breaker also wins after claiming `b`. -/
theorem BreakerWinsAt.of_dominated {a b : C} (hab : ∀ j, a ∈ W j → b ∈ W j)
    {p : MakerBreakerRole} {F M : Finset C} (ha : a ∈ F) (hb : b ∈ F) (hbM : b ∉ M)
    (h : BreakerWinsAt W p (F.erase a) M) : BreakerWinsAt W p (F.erase b) M := by
  refine OpponentWinsAt.of_swap ha hb (fun N hN hW j hj => ?_) h
  have hbj : b ∉ W j := fun hbW =>
    (Finset.mem_union.1 (hj hbW)).elim (fun hbN => (Finset.mem_erase.1 (hN hbN)).1 rfl) hbM
  have haj : a ∉ W j := fun haW => hbj (hab j haW)
  refine hW j fun x hx => ?_
  have hxa : x ≠ a := fun e => haj (e ▸ hx)
  have hxb : x ≠ b := fun e => hbj (e ▸ hx)
  rcases Finset.mem_union.1 (hj hx) with hxN | hxM
  · refine Finset.mem_union_left _ ?_
    simpa only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      using hxN
  · exact Finset.mem_union_right _ hxM

/-- Invariant strategy for Maker (with Breaker to move). -/
theorem MakerWinsAt.of_invariant (Good : Finset C → Finset C → Prop)
    (hfin : ∀ M, Good ∅ M → ∃ j, W j ⊆ M)
    (hstep : ∀ F M, Good F M → F.Nonempty → ∀ x ∈ F,
      ∃ y ∈ F.erase x, Good ((F.erase x).erase y) (insert y M)) :
    ∀ F M, Good F M → MakerWinsAt W .breaker F M :=
  OwnerWinsAt.of_invariant Good hfin fun F M hG hne x hx =>
    let ⟨y, hy, hG'⟩ := hstep F M hG hne x hx
    ⟨x, hx, fun _ _ hW => by simpa using hW, y, hy, hG'⟩

/-- Invariant strategy for Breaker (with Breaker to move). -/
theorem BreakerWinsAt.of_invariant (Good : Finset C → Finset C → Prop)
    (hfin : ∀ M, Good ∅ M → ∀ j, ¬ W j ⊆ M)
    (hstep : ∀ F M, Good F M → F.Nonempty →
      ∃ x ∈ F, (F.erase x).Nonempty ∧
        ∀ y ∈ F.erase x, Good ((F.erase x).erase y) (insert y M)) :
    ∀ F M, Good F M → BreakerWinsAt W .breaker F M :=
  OpponentWinsAt.of_invariant Good hfin hstep

omit [DecidableEq C] in
private theorem monotone_exists_subset (W : J → Finset C) :
    Monotone (fun S : Finset C => ∃ j, W j ⊆ S) :=
  fun _ _ hsub ⟨j, hj⟩ => ⟨j, hj.trans hsub⟩

/-- Holding more cells never hurts Maker. -/
theorem MakerWinsAt.mono {p : MakerBreakerRole} {F M₁ M₂ : Finset C} (hM : M₁ ⊆ M₂)
    (hw : MakerWinsAt W p F M₁) : MakerWinsAt W p F M₂ :=
  OwnerWinsAt.mono_win (monotone_exists_subset W) hM hw

/-- **First-player advantage for Maker**: if Maker wins with Breaker to move, Maker also wins with
Maker to move. -/
theorem MakerWinsAt.of_breaker_turn {F M : Finset C} (hw : MakerWinsAt W .breaker F M) :
    MakerWinsAt W .maker F M :=
  OwnerWinsAt.of_opponent_turn (monotone_exists_subset W) hw

/-- Once Maker holds a winning set, Maker wins regardless of remaining free cells. -/
theorem MakerWinsAt.of_won {j : J} {p : MakerBreakerRole} {F M : Finset C} (hj : W j ⊆ M) :
    MakerWinsAt W p F M :=
  OwnerWinsAt.of_done (monotone_exists_subset W) ⟨j, hj⟩

/-- **One-cell threat**: if Maker needs only a free cell `c` to complete a winning set, Maker wins
when to move. -/
theorem MakerWinsAt.of_one {j : J} {c : C} {F M : Finset C} (hc : c ∈ F)
    (hj : W j ⊆ insert c M) : MakerWinsAt W .maker F M :=
  OwnerWinsAt.of_one (monotone_exists_subset W) hc ⟨j, hj⟩

/-- **Double threat (fork)**: if two distinct free cells `c₁`, `c₂` each complete a winning set for
Maker, Maker wins even with Breaker to move. -/
theorem MakerWinsAt.of_two {j₁ j₂ : J} {c₁ c₂ : C} {F M : Finset C} (hne : c₁ ≠ c₂)
    (h₁ : c₁ ∈ F) (h₂ : c₂ ∈ F) (hj₁ : W j₁ ⊆ insert c₁ M) (hj₂ : W j₂ ⊆ insert c₂ M) :
    MakerWinsAt W .breaker F M :=
  OwnerWinsAt.of_two (monotone_exists_subset W) hne h₁ h₂ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩

end Cslib.GameTheory.Positional
