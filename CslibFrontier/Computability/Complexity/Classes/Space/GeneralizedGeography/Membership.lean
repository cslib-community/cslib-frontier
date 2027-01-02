/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.GeneralizedGeography
public import CslibFrontier.Computability.Complexity.Classes.Space.PerfectInfoGame
import CslibFrontier.Tactic.PolyTime

/-!
# Generalized Geography is in `PSPACE`

The game of an instance (`Cslib.Complexity.GeneralizedGeography.game`) is a game of perfect
information whose moves are the vertices the token moves to. After the moves `h`, the vertices
visited are `h.reverse ++ [start]` (`Cslib.Complexity.GeneralizedGeography.visited`), most recent
first, so a move `w` visits `w :: visited`, as in the backward induction
`Cslib.Complexity.Graph.GeographyWins`. A legal play is one whose visited vertices form a path
along arcs without repetition and whose moves are declared vertices; the start need not be
declared. The first player moves after an even number of moves, and the player to move at a
finished play has lost.

The first player has a winning strategy in this game exactly when the instance is in
`GeneralizedGeography` (`Cslib.Complexity.GeneralizedGeography.mem_iff_exists_isWinning`), by
backward induction on the unvisited declared vertices. The moves are distinct declared vertices,
so a play has at most as many moves as there are declared vertices, the legal moves are the
declared vertices passing a polynomial-time test, and membership in `PSPACE` is the one of games
given by computable rules (`Cslib.Complexity.GameFamily.exists_isWinning_mem_PSPACE`).

## Main definitions

* `Cslib.Complexity.GeneralizedGeography.game`: the game of an instance.
* `Cslib.Complexity.GeneralizedGeography.legal`: the test of a move.
* `Cslib.Complexity.GeneralizedGeography.family`: Generalized Geography as a family of games given
  by computable rules.

## Main results

* `Cslib.Complexity.GeneralizedGeography.append_mem_tree_iff`: the legal moves.
* `Cslib.Complexity.GeneralizedGeography.length_le`: a play has at most as many moves as there are
  declared vertices.
* `Cslib.Complexity.GeneralizedGeography.mem_iff_exists_isWinning`: an instance is in
  `GeneralizedGeography` exactly when the first player has a winning strategy in its game.
* `Cslib.Complexity.GeneralizedGeography_mem_PSPACE`: Generalized Geography is in `PSPACE`.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Theorem 8.14][Sipser2013]
* [D. Lichtenstein, M. Sipser, *GO is polynomial-space hard*][LichtensteinSipser1980]
-/

@[expose] public section

namespace Cslib.Complexity

namespace GeneralizedGeography

open GameTheory Turing.MultiTapeTM

variable {x : GeneralizedGeographyInstance} {h : List ℕ} {a : ℕ}

/-! ### The game -/

/-- The vertices visited after the moves `h`, most recent first. -/
def visited (x : GeneralizedGeographyInstance) (h : List ℕ) : List ℕ := h.reverse ++ [x.start]

/-- The vertex of the token after the moves `h`. -/
def current (x : GeneralizedGeographyInstance) (h : List ℕ) : ℕ := (visited x h).headD x.start

theorem visited_append_singleton : visited x (h ++ [a]) = a :: visited x h := by
  simp [visited]

theorem current_append_singleton : current x (h ++ [a]) = a := by
  simp [current, visited_append_singleton]

theorem head?_visited : (visited x h).head? = some (current x h) := by
  unfold current visited
  cases h.reverse <;> rfl

/-- The moves `h` are a legal play: the visited vertices form a path along arcs, most recent
first, without repetition, and the moves are declared vertices. -/
def IsPlay (x : GeneralizedGeographyInstance) (h : List ℕ) : Prop :=
  (visited x h).IsChain (fun w v => (v, w) ∈ x.graph.edges) ∧ (visited x h).Nodup ∧
    ∀ w ∈ h, w ∈ x.graph.vertices

/-- The test of a move `w` after the moves `h`: an arc leads from the token to `w`, a declared
vertex not visited yet. -/
def legal (x : GeneralizedGeographyInstance) (h : List ℕ) (w : ℕ) : Bool :=
  decide ((current x h, w) ∈ x.graph.edges) && decide (w ∈ x.graph.vertices) &&
    !decide (w ∈ visited x h)

theorem legal_eq_true_iff : legal x h a = true ↔
    (current x h, a) ∈ x.graph.edges ∧ a ∈ x.graph.vertices ∧ a ∉ visited x h := by
  simp [legal, and_assoc]

theorem isPlay_append_singleton : IsPlay x (h ++ [a]) ↔ IsPlay x h ∧ legal x h a = true := by
  simp only [IsPlay, legal_eq_true_iff, visited_append_singleton, List.isChain_cons,
    head?_visited, Option.mem_def, Option.some.injEq, forall_eq', List.nodup_cons,
    List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨⟨he, hc⟩, ⟨hn, hd⟩, hv⟩
    exact ⟨⟨hc, hd, fun w hw => hv w (.inl hw)⟩, he, hv a (.inr rfl), hn⟩
  · rintro ⟨⟨hc, hd, hv⟩, he, ha, hn⟩
    exact ⟨⟨he, hc⟩, ⟨hn, hd⟩, fun w hw => hw.elim (hv w) fun e => e ▸ ha⟩

/-- **The game of Generalized Geography**: the moves are the vertices the token moves to, the
first player moves after an even number of moves, and the player to move at a finished play has
lost. -/
def game (x : GeneralizedGeographyInstance) : PerfectInfoGame ℕ where
  tree := ⟨{h | IsPlay x h}, fun _ _ hh => (isPlay_append_singleton.1 hh).1⟩
  nil_mem := by simp [IsPlay, visited]
  turn h := decide (h.length % 2 = 0)
  winner h := decide (h.length % 2 = 1)

theorem mem_tree : h ∈ (game x).tree ↔ IsPlay x h := Iff.rfl

/-- **The legal moves**: those passing the test. -/
theorem append_mem_tree_iff (hh : h ∈ (game x).tree) :
    h ++ [a] ∈ (game x).tree ↔ legal x h a = true := by
  rw [mem_tree, isPlay_append_singleton]
  exact and_iff_right hh

/-- **A play has at most as many moves as there are declared vertices**, since its moves are
distinct declared vertices. -/
theorem length_le (hh : h ∈ (game x).tree) : h.length ≤ x.graph.vertices.length := by
  have hd : h.Nodup := List.nodup_reverse.1 (List.nodup_append.1 hh.2.1).1
  rw [← List.toFinset_card_of_nodup hd]
  exact (Finset.card_le_card fun w hw => List.mem_toFinset.2 (hh.2.2 w (List.mem_toFinset.1 hw))
    ).trans (List.toFinset_card_le _)

/-! ### The game is Generalized Geography -/

/-- **Backward induction is Generalized Geography**: from a play with fewer than `k` unvisited
declared vertices, the player to move can force a win within `k` moves exactly when that player
wins Generalized Geography. -/
theorem canWin_turn_iff : ∀ k h, h ∈ (game x).tree →
    (x.graph.vertices.toFinset \ (visited x h).toFinset).card < k →
    ((game x).CanWin ((game x).turn h) k h ↔ x.graph.GeographyWins (visited x h) (current x h))
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, h, hh, hk => by
    have hrec (a : ℕ) (ha : legal x h a = true) : (game x).CanWin ((game x).turn h) k (h ++ [a]) ↔
        ¬x.graph.GeographyWins (a :: visited x h) a := by
      obtain ⟨-, hv, hn⟩ := legal_eq_true_iff.1 ha
      have hturn : (game x).turn (h ++ [a]) = !(game x).turn h := by
        simp only [game, List.length_append, List.length_singleton]
        rcases Nat.mod_two_eq_zero_or_one h.length with e | e <;> simp [Nat.add_mod, e]
      have := Graph.card_sdiff_cons_lt hv hn
      have ih := canWin_turn_iff k (h ++ [a]) ((append_mem_tree_iff hh).2 ha)
        (by rw [visited_append_singleton]; omega)
      rw [visited_append_singleton, current_append_singleton, hturn] at ih
      rw [← ih, PerfectInfoGame.not_canWin_iff, Bool.not_not]
    have hwin : (game x).winner h ≠ (game x).turn h := by
      simp only [game]
      rcases Nat.mod_two_eq_zero_or_one h.length with e | e <;> simp [e]
    simp only [PerfectInfoGame.CanWin, ↓reduceIte]
    rw [Graph.geographyWins_iff]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, hw⟩ := h2 fun ho => hwin (h1 ho)
      have hl := (append_mem_tree_iff hh).1 ha
      obtain ⟨he, hv, hn⟩ := legal_eq_true_iff.1 hl
      exact ⟨a, he, hv, hn, (hrec a hl).1 hw⟩
    · rintro ⟨a, he, hv, hn, hw⟩
      have hl : legal x h a = true := legal_eq_true_iff.2 ⟨he, hv, hn⟩
      have hno : ¬(game x).IsOver h := fun ho => ho a ((append_mem_tree_iff hh).2 hl)
      exact ⟨fun ho => absurd ho hno, fun _ => ⟨a, (append_mem_tree_iff hh).2 hl, (hrec a hl).2 hw⟩⟩

/-- **Generalized Geography is the existence of a winning strategy**: an instance is in
`GeneralizedGeography` exactly when the first player has a winning strategy in its game. -/
theorem mem_iff_exists_isWinning (x : GeneralizedGeographyInstance) :
    x ∈ GeneralizedGeography ↔ ∃ σ : (game x).Strategy true, σ.IsWinning := by
  rw [(game x).exists_isWinning_iff_canWin (n := x.graph.vertices.length + 1) fun h hh =>
    (length_le hh).trans (Nat.le_succ _)]
  have hk : (x.graph.vertices.toFinset \ (visited x []).toFinset).card <
      x.graph.vertices.length + 1 :=
    Nat.lt_succ_of_le ((Finset.card_le_card Finset.sdiff_subset).trans (List.toFinset_card_le _))
  exact (canWin_turn_iff _ [] (game x).nil_mem hk).symm

/-! ### Membership in `PSPACE` -/

/-- **Generalized Geography as a family of games given by computable rules**: the candidate moves
are the declared vertices. -/
def family : GameFamily GeneralizedGeographyInstance where
  game := game
  moves x := x.graph.vertices
  legal := legal
  append_mem_tree_iff x h hh a := by
    rw [append_mem_tree_iff hh]
    exact ⟨fun hl => ⟨(legal_eq_true_iff.1 hl).2.1, hl⟩, And.right⟩
  length_le _ _ hh := length_le hh

end GeneralizedGeography

open GeneralizedGeography Turing.MultiTapeTM

/-- **Generalized Geography is in `PSPACE`** [Sipser, Theorem 8.14][Sipser2013]: it is a game of
perfect information given by computable rules. -/
theorem GeneralizedGeography_mem_PSPACE :
    GeneralizedGeography ∈ PSPACE encGeneralizedGeography := by
  have hlegal : ComputableInPolyTime
      (fun p : (GeneralizedGeographyInstance × List ℕ) × ℕ => family.legal p.1.1 p.1.2 p.2)
      (encProd (encProd encGeneralizedGeography (encList encNat)) encNat) encBool := by
    polytime [family, legal, current, visited]
  have hturn : ComputableInPolyTime
      (fun p : GeneralizedGeographyInstance × List ℕ => (family.game p.1).turn p.2)
      (encProd encGeneralizedGeography (encList encNat)) encBool := by
    polytime [family, game]
  have hwinner : ComputableInPolyTime
      (fun p : GeneralizedGeographyInstance × List ℕ => (family.game p.1).winner p.2)
      (encProd encGeneralizedGeography (encList encNat)) encBool := by
    polytime [family, game]
  convert family.exists_isWinning_mem_PSPACE (fun _ => true)
    (by polytime [family] : ComputableInPolyTime family.moves encGeneralizedGeography
      (encList encNat)) hlegal hturn hwinner (by polytime)
  exact mem_iff_exists_isWinning _

end Cslib.Complexity
