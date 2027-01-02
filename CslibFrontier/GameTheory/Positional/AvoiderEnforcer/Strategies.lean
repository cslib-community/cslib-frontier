/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.AvoiderEnforcer.Positions
import CslibFrontier.GameTheory.Positional.Strategies

/-!
# Avoider-enforcer games: strategies

Three ways to show that a player wins an avoider-enforcer game, instantiated from the shared
positional-game strategies (`Cslib.GameTheory.Positional.Strategies`):

* **Pairing** (`AvoiderWinsAt.of_pair`, `EnforcerWinsAt.of_pair`).
* **Switch domination** (`AvoiderWinsAt.of_dominated`).
* **Invariants** (`AvoiderWinsAt.of_invariant`, `EnforcerWinsAt.of_invariant`), plus the
  enforcer's endgame lemmas (`EnforcerWinsAt.of_lost`, `EnforcerWinsAt.of_one`).

## Main results

* `Cslib.GameTheory.Positional.AvoiderWinsAt.of_pair`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.of_pair`: a pair of free cells may be assumed played.
* `Cslib.GameTheory.Positional.AvoiderWinsAt.of_dominated`: switch domination.
* `Cslib.GameTheory.Positional.AvoiderWinsAt.of_invariant`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.of_invariant`: invariants.
* `Cslib.GameTheory.Positional.EnforcerWinsAt.of_lost`,
  `Cslib.GameTheory.Positional.EnforcerWinsAt.of_one`: the enforcer wins once the avoider holds an
  avoider set, or all of one but a free cell.
-/

public section

namespace Cslib.GameTheory.Positional

variable {C J : Type*} [DecidableEq C] {A : J → Finset C}

/-! ### Pairing -/

/-- **The avoider may assume a pair played**: if the avoider wins from the position in which they
hold `u` and the enforcer holds `v`, and holding `v` instead of `u` at the end never makes the
avoider lose, then the avoider wins with `u` and `v` free. -/
theorem AvoiderWinsAt.of_pair {u v : C} (huv : u ≠ v) {p : Role} {F M : Finset C} (hu : u ∉ F)
    (hv : v ∉ F) (hdom : ∀ N ⊆ M ∪ F, (∀ j, ¬ A j ⊆ insert u N) → ∀ j, ¬ A j ⊆ insert v N)
    (hw : AvoiderWinsAt A p F (insert u M)) : AvoiderWinsAt A p (insert u (insert v F)) M :=
  avoiderWinsAt_iff_ownerWinsAt.2
    (OwnerWinsAt.of_pair huv hu hv hdom (avoiderWinsAt_iff_ownerWinsAt.1 hw))

/-- **The enforcer may assume a pair played**: if the enforcer wins from the position in which the
avoider holds `u` and the enforcer holds `v`, and the avoider holding `v` instead of `u` at the end
never makes the avoider win, then the enforcer wins with `u` and `v` free. -/
theorem EnforcerWinsAt.of_pair {u v : C} (huv : u ≠ v) {p : Role} {F M : Finset C} (hu : u ∉ F)
    (hv : v ∉ F) (hdom : ∀ N ⊆ M ∪ F, (∃ j, A j ⊆ insert u N) → ∃ j, A j ⊆ insert v N)
    (hw : EnforcerWinsAt A p F (insert u M)) : EnforcerWinsAt A p (insert u (insert v F)) M :=
  enforcerWinsAt_iff_opponentWinsAt.2
    (OpponentWinsAt.of_pair huv hu hv hdom (enforcerWinsAt_iff_opponentWinsAt.1 hw))

/-! ### Switch domination -/

private theorem swap_avoid_cond {a b : C} (hab : ∀ j, a ∈ A j → b ∈ A j) {F M : Finset C}
    (hbM : b ∉ M) {N : Finset C} (hN : N ⊆ F.erase b)
    (hl : ∀ j, ¬ A j ⊆ N.map (Equiv.swap a b).toEmbedding ∪ M) : ∀ j, ¬ A j ⊆ N ∪ M := by
  intro j hj
  have hbj : b ∉ A j := fun hbA =>
    (Finset.mem_union.1 (hj hbA)).elim (fun hbN => (Finset.mem_erase.1 (hN hbN)).1 rfl) hbM
  have haj : a ∉ A j := fun haA => hbj (hab j haA)
  refine hl j fun x hx => ?_
  have hxa : x ≠ a := fun e => haj (e ▸ hx)
  have hxb : x ≠ b := fun e => hbj (e ▸ hx)
  rcases Finset.mem_union.1 (hj hx) with hxN | hxM
  · refine Finset.mem_union_left _ ?_
    simpa only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      using hxN
  · exact Finset.mem_union_right _ hxM

/-- **Switch domination**: if every avoider set that contains `a` also contains `b`, and the
avoider wins after the enforcer claims `a`, then the avoider also wins after the enforcer claims
`b`. -/
theorem AvoiderWinsAt.of_dominated {a b : C} (hab : ∀ j, a ∈ A j → b ∈ A j) {p : Role}
    {F M : Finset C} (ha : a ∈ F) (hb : b ∈ F) (hbM : b ∉ M)
    (h : AvoiderWinsAt A p (F.erase a) M) : AvoiderWinsAt A p (F.erase b) M :=
  avoiderWinsAt_iff_ownerWinsAt.2
    (OwnerWinsAt.of_swap ha hb (fun _ hN hl => swap_avoid_cond hab hbM hN hl)
      (avoiderWinsAt_iff_ownerWinsAt.1 h))

/-! ### Invariants -/

/-- **Invariants for the avoider**: if the property `Good` of positions with the enforcer to move
implies that the free cells and the avoider's cells are disjoint, implies at the end that the
avoider holds no avoider set, and can be restored after every enforcer move `x` by an avoider
reply, possibly answering as if the enforcer had claimed a cell `x'` switch-dominated by `x`
instead, then the avoider wins from every position with `Good`. -/
theorem AvoiderWinsAt.of_invariant (Good : Finset C → Finset C → Prop)
    (hdisj : ∀ F M, Good F M → Disjoint F M)
    (hfin : ∀ M, Good ∅ M → ∀ j, ¬ A j ⊆ M)
    (hstep : ∀ F M, Good F M → F.Nonempty →
      ∀ x ∈ F, ∃ x' ∈ F, (∀ j, x' ∈ A j → x ∈ A j) ∧
        ∃ y ∈ F.erase x', Good ((F.erase x').erase y) (insert y M)) :
    ∀ F M, Good F M → AvoiderWinsAt A .enforcer F M := fun F M hG =>
  avoiderWinsAt_iff_ownerWinsAt.2 <|
    OwnerWinsAt.of_invariant Good hfin
      (fun F M hG hne x hx =>
        let ⟨x', hx', hdom, y, hy, hG'⟩ := hstep F M hG hne x hx
        ⟨x', hx', fun _ hN hl =>
          swap_avoid_cond hdom (Finset.disjoint_left.1 (hdisj F M hG) hx) hN hl, y, hy, hG'⟩)
      F M hG

/-- **Invariants for the enforcer**: if the property `Good` of positions with the enforcer to move
implies at the end that the avoider holds an avoider set, and the enforcer has a move after which
every avoider reply restores it, then the enforcer wins from every position with `Good`. -/
theorem EnforcerWinsAt.of_invariant (Good : Finset C → Finset C → Prop)
    (hfin : ∀ M, Good ∅ M → ∃ j, A j ⊆ M)
    (hstep : ∀ F M, Good F M → F.Nonempty →
      ∃ x ∈ F, (F.erase x).Nonempty ∧
        ∀ y ∈ F.erase x, Good ((F.erase x).erase y) (insert y M)) :
    ∀ F M, Good F M → EnforcerWinsAt A .enforcer F M := fun F M hG =>
  enforcerWinsAt_iff_opponentWinsAt.2 (OpponentWinsAt.of_invariant Good hfin hstep F M hG)

/-! ### The enforcer's endgame -/

private theorem monotone_exists_subset_ae (A : J → Finset C) :
    Monotone (fun S : Finset C => ∃ j, A j ⊆ S) :=
  fun _ _ hsub ⟨j, hj⟩ => ⟨j, hj.trans hsub⟩

/-- Once the avoider holds an avoider set, the enforcer wins. -/
theorem EnforcerWinsAt.of_lost {j : J} {p : Role} {F M : Finset C} (hj : A j ⊆ M) :
    EnforcerWinsAt A p F M :=
  enforcerWinsAt_iff_opponentWinsAt.2 (OpponentWinsAt.of_done (monotone_exists_subset_ae A) ⟨j, hj⟩)

/-- **One missing cell**: if the avoider holds all cells of an avoider set but the free cell `c`,
the enforcer, to move with an even number of free cells, wins by never claiming `c`. -/
theorem EnforcerWinsAt.of_one {j : J} {c : C} {F M : Finset C} (hev : Even F.card) (hc : c ∈ F)
    (hj : A j ⊆ insert c M) : EnforcerWinsAt A .enforcer F M :=
  enforcerWinsAt_iff_opponentWinsAt.2
    (OpponentWinsAt.of_one (monotone_exists_subset_ae A) hev hc ⟨j, hj⟩)

end Cslib.GameTheory.Positional
