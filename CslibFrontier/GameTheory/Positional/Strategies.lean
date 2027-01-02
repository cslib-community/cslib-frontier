/-
Copyright (c) 2027 Peter Selinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.Positions

/-!
# Positional games: pairing, domination, invariants and monotonicity strategies

Generic strategy principles for tracked-set positional games
(`Cslib.GameTheory.Positional.OwnerWinsAt` and `Cslib.GameTheory.Positional.OpponentWinsAt`),
applicable to both avoider-enforcer and Maker-Breaker rules.

* **Pairing** (`OwnerWinsAt.of_pair`, `OpponentWinsAt.of_pair`): either player may assume a free
  pair `{u, v}` has been played (`owner` holding `u`, `opponent` holding `v`) whenever swapping
  `u` to `v` in every reachable final set preserves their win.
* **Switch domination** (`OwnerWinsAt.of_swap`, `OpponentWinsAt.of_swap`,
  `OwnerWinsAt.of_swap_claim`): swapping two free cells `a` and `b` shows that one move is no worse
  than another.
* **Invariants** (`OwnerWinsAt.of_invariant`, `OpponentWinsAt.of_invariant`): a position invariant
  that holds at the start, is preserved across every move-reply pair, and guarantees a win when no
  free cells remain.
* **Monotone winning conditions**: when `Monotone W` holds (as for Maker in Maker-Breaker or the
  enforcer in avoider-enforcer), extra claimed cells help (`OwnerWinsAt.mono_win`), moving first is
  an advantage for `owner` (`OwnerWinsAt.of_opponent_turn`), an already-won position stays won
  (`OwnerWinsAt.of_done`, `OpponentWinsAt.of_done`), and one-cell or two-cell threats decide the
  endgame (`OwnerWinsAt.of_one`, `OwnerWinsAt.of_two`, `OpponentWinsAt.of_one`).

## Main results

* `Cslib.GameTheory.Positional.OwnerWinsAt.of_pair`,
  `Cslib.GameTheory.Positional.OpponentWinsAt.of_pair`: pairing strategy.
* `Cslib.GameTheory.Positional.OwnerWinsAt.of_swap`,
  `Cslib.GameTheory.Positional.OpponentWinsAt.of_swap`,
  `Cslib.GameTheory.Positional.OwnerWinsAt.of_swap_claim`: switch domination.
* `Cslib.GameTheory.Positional.OwnerWinsAt.of_invariant`,
  `Cslib.GameTheory.Positional.OpponentWinsAt.of_invariant`: invariant strategies.
* `Cslib.GameTheory.Positional.OwnerWinsAt.mono_win`,
  `Cslib.GameTheory.Positional.OwnerWinsAt.of_opponent_turn`,
  `Cslib.GameTheory.Positional.OwnerWinsAt.of_done`,
  `Cslib.GameTheory.Positional.OwnerWinsAt.of_one`,
  `Cslib.GameTheory.Positional.OwnerWinsAt.of_two`,
  `Cslib.GameTheory.Positional.OpponentWinsAt.of_done`,
  `Cslib.GameTheory.Positional.OpponentWinsAt.of_one`: monotonicity and endgame strategies.
-/

public section

namespace Cslib.GameTheory.Positional

variable {C : Type*} [DecidableEq C] {W : Finset C → Prop}

/-! ### Pairing -/

section Pairing

variable {u v : C}

private theorem erase_insert_insert {F : Finset C} {x : C} (hu : u ∉ F) (hv : v ∉ F)
    (hx : x ∈ F) : (insert u (insert v F)).erase x = insert u (insert v (F.erase x)) := by
  rw [Finset.erase_insert_of_ne (by rintro rfl; exact hu hx),
    Finset.erase_insert_of_ne (by rintro rfl; exact hv hx)]

private theorem erase_pair (huv : u ≠ v) :
    (insert u (insert v (∅ : Finset C))).erase u = {v} ∧
      (insert u (insert v (∅ : Finset C))).erase v = {u} := by
  constructor <;> ext y <;> simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    <;> grind

/-- **`owner` may assume a pair played**: if `owner` wins holding `u` while `opponent` holds `v`,
and holding `v` instead of `u` at the end preserves `W`, then `owner` wins with `u` and `v` free. -/
theorem OwnerWinsAt.of_pair (huv : u ≠ v) {p : Side} {F M : Finset C} (hu : u ∉ F)
    (hv : v ∉ F) (hdom : ∀ N ⊆ M ∪ F, W (insert u N) → W (insert v N))
    (hw : OwnerWinsAt W p F (insert u M)) : OwnerWinsAt W p (insert u (insert v F)) M := by
  have hswitch {F M : Finset C}
      (hdom : ∀ N ⊆ M ∪ F, W (insert u N) → W (insert v N)) {p : Side}
      (h : OwnerWinsAt W p F (insert u M)) : OwnerWinsAt W p F (insert v M) := by
    have := OwnerWinsAt.transfer (S := {u}) (S' := {v})
      (fun N hN hl => by simpa using hdom N hN (by simpa using hl)) (by simpa using h)
    simpa using this
  generalize hM : insert u M = M₀ at hw
  induction hw generalizing M with
  | @done p F _ hF hl =>
    subst hM hF
    have hl' := hdom M (by simp) hl
    obtain ⟨e₁, e₂⟩ := erase_pair huv
    cases p with
    | owner =>
      refine .owner v (by simp) ?_
      rw [e₂]
      refine .opponent (by simp) fun x hx => ?_
      rw [Finset.mem_singleton] at hx
      subst hx
      exact .done (by simp) hl'
    | opponent =>
      refine .opponent (by simp) fun x hx => ?_
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl
      · rw [e₁]
        exact .owner v (by simp) (.done (by simp) hl')
      · rw [e₂]
        exact .owner u (by simp) (.done (by simp) hl)
  | @owner F _ x hx _ ih =>
    subst hM
    refine .owner x (by simp [hx]) ?_
    rw [erase_insert_insert hu hv hx]
    refine ih (fun h => hu (Finset.mem_of_mem_erase h)) (fun h => hv (Finset.mem_of_mem_erase h))
      (fun N hN => hdom N (hN.trans ?_)) (Finset.insert_comm _ _ _)
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hy ⊢
    rcases hy with (rfl | hy) | ⟨-, hy⟩ <;> simp_all
  | @opponent F _ hne h ih =>
    subst hM
    refine .opponent (by simp) fun y hy => ?_
    by_cases hyF : y ∈ F
    · rw [erase_insert_insert hu hv hyF]
      exact ih y hyF (fun h => hu (Finset.mem_of_mem_erase h))
        (fun h => hv (Finset.mem_of_mem_erase h))
        (fun N hN => hdom N (hN.trans (Finset.union_subset_union_right
          (Finset.erase_subset _ _)))) rfl
    · simp only [Finset.mem_insert, hyF, or_false] at hy
      rcases hy with rfl | rfl
      · rw [Finset.erase_insert (by simp [hu, huv])]
        refine .owner v (by simp) ?_
        rw [Finset.erase_insert hv]
        exact hswitch hdom (.opponent hne h)
      · rw [Finset.erase_insert_of_ne huv, Finset.erase_insert hv]
        exact .owner u (by simp) (by rw [Finset.erase_insert hu]; exact .opponent hne h)

/-- **`opponent` may assume a pair played**: if `opponent` wins when `owner` holds `u` and
`opponent` holds `v`, and `owner` holding `v` instead of `u` at the end preserves `W`, then
`opponent` wins with `u` and `v` free. -/
theorem OpponentWinsAt.of_pair (huv : u ≠ v) {p : Side} {F M : Finset C} (hu : u ∉ F)
    (hv : v ∉ F) (hdom : ∀ N ⊆ M ∪ F, W (insert u N) → W (insert v N))
    (hw : OpponentWinsAt W p F (insert u M)) : OpponentWinsAt W p (insert u (insert v F)) M := by
  have hswitch {F M : Finset C}
      (hdom : ∀ N ⊆ M ∪ F, W (insert u N) → W (insert v N)) {p : Side}
      (h : OpponentWinsAt W p F (insert u M)) : OpponentWinsAt W p F (insert v M) := by
    have := OpponentWinsAt.transfer (S := {u}) (S' := {v})
      (fun N hN hl => by simpa using hdom N hN (by simpa using hl)) (by simpa using h)
    simpa using this
  generalize hM : insert u M = M₀ at hw
  induction hw generalizing M with
  | @done p F _ hF hl =>
    subst hM hF
    have hl' := hdom M (by simp) hl
    obtain ⟨e₁, e₂⟩ := erase_pair huv
    cases p with
    | owner =>
      refine .owner (by simp) fun x hx => ?_
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl
      · rw [e₁]
        exact .opponent v (by simp) (.done (by simp) hl)
      · rw [e₂]
        exact .opponent u (by simp) (.done (by simp) hl')
    | opponent =>
      refine .opponent u (by simp) ?_
      rw [e₁]
      refine .owner (by simp) fun x hx => ?_
      rw [Finset.mem_singleton] at hx
      subst hx
      exact .done (by simp) hl'
  | @owner F _ hne h ih =>
    subst hM
    refine .owner (by simp) fun y hy => ?_
    by_cases hyF : y ∈ F
    · rw [erase_insert_insert hu hv hyF]
      refine ih y hyF (fun h => hu (Finset.mem_of_mem_erase h))
        (fun h => hv (Finset.mem_of_mem_erase h)) (fun N hN => hdom N (hN.trans ?_))
        (Finset.insert_comm _ _ _)
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hz ⊢
      rcases hz with (rfl | hz) | ⟨-, hz⟩ <;> simp_all
    · simp only [Finset.mem_insert, hyF, or_false] at hy
      rcases hy with rfl | rfl
      · rw [Finset.erase_insert (by simp [hu, huv])]
        refine .opponent v (by simp) ?_
        rw [Finset.erase_insert hv]
        exact .owner hne h
      · rw [Finset.erase_insert_of_ne huv, Finset.erase_insert hv]
        refine .opponent u (by simp) ?_
        rw [Finset.erase_insert hu]
        exact hswitch hdom (.owner hne h)
  | @opponent F _ x hx _ ih =>
    subst hM
    refine .opponent x (by simp [hx]) ?_
    rw [erase_insert_insert hu hv hx]
    exact ih (fun h => hu (Finset.mem_of_mem_erase h)) (fun h => hv (Finset.mem_of_mem_erase h))
      (fun N hN => hdom N (hN.trans (Finset.union_subset_union_right
        (Finset.erase_subset _ _)))) rfl

end Pairing

/-! ### Switch domination -/

section SwitchDomination

private theorem map_swap_erase {a b : C} {F : Finset C} (hab : a ≠ b) (ha : a ∈ F) (hb : b ∈ F) :
    (F.erase a).map (Equiv.swap a b).toEmbedding = F.erase b := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, ⟨hxa, hx⟩, rfl⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all [Ne.symm hab]
  · intro ⟨hyb, hy⟩
    refine ⟨Equiv.swap a b y, ?_, by simp⟩
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all [Ne.symm hab]

private theorem map_swap_involutive {a b : C} (S : Finset C) :
    (S.map (Equiv.swap a b).toEmbedding).map (Equiv.swap a b).toEmbedding = S := by
  ext y
  simp [Finset.mem_map_equiv]

/-- **Switch domination for `owner` (after an `opponent` move)**: if swapping `a` and `b` in every
subset `N ⊆ F.erase b` preserves `W (· ∪ M)` from the swapped set to the original set, then `owner`
winning after `opponent` claims `a` implies `owner` wins after `opponent` claims `b`. -/
theorem OwnerWinsAt.of_swap {a b : C} {p : Side} {F M : Finset C} (ha : a ∈ F) (hb : b ∈ F)
    (hdom : ∀ N ⊆ F.erase b, W (N.map (Equiv.swap a b).toEmbedding ∪ M) → W (N ∪ M))
    (h : OwnerWinsAt W p (F.erase a) M) : OwnerWinsAt W p (F.erase b) M := by
  by_cases hab : a = b
  · subst hab; exact h
  let e := (Equiv.swap a b).toEmbedding
  have h' : OwnerWinsAt (fun S => W (S.map e)) p ((F.erase a).map e) (M.map e) :=
    (ownerWinsAt_map_iff e (fun S => by simp [e, map_swap_involutive])).2 h
  rw [map_swap_erase hab ha hb] at h'
  have := OwnerWinsAt.transfer (W₁ := fun S => W (S.map e)) (W₂ := W) (S := M.map e) (S' := M)
    (M := ∅) (fun N hN hW => by
      simp only [Finset.empty_union] at hN
      refine hdom N hN ?_
      simpa [e, Finset.map_union, map_swap_involutive] using hW) (by simpa using h')
  simpa using this

/-- **Switch domination for `opponent` (after an `opponent` move)**: if swapping `a` and `b` in
every subset `N ⊆ F.erase b` preserves `W (· ∪ M)` from the swapped set to the original set, then
`opponent` winning after claiming `a` implies `opponent` wins after claiming `b`. -/
theorem OpponentWinsAt.of_swap {a b : C} {p : Side} {F M : Finset C} (ha : a ∈ F) (hb : b ∈ F)
    (hdom : ∀ N ⊆ F.erase b, W (N.map (Equiv.swap a b).toEmbedding ∪ M) → W (N ∪ M))
    (h : OpponentWinsAt W p (F.erase a) M) : OpponentWinsAt W p (F.erase b) M := by
  by_cases hab : a = b
  · subst hab; exact h
  let e := (Equiv.swap a b).toEmbedding
  have h' : OpponentWinsAt (fun S => W (S.map e)) p ((F.erase a).map e) (M.map e) :=
    (opponentWinsAt_map_iff e (fun S => by simp [e, map_swap_involutive])).2 h
  rw [map_swap_erase hab ha hb] at h'
  have := OpponentWinsAt.transfer (W₁ := fun S => W (S.map e)) (W₂ := W) (S := M.map e) (S' := M)
    (M := ∅) (fun N hN hW => by
      simp only [Finset.empty_union] at hN
      refine hdom N hN ?_
      simpa [e, Finset.map_union, map_swap_involutive] using hW) (by simpa using h')
  simpa using this

/-- **Switch domination for `owner` (comparing two `owner` moves)**: if `owner` wins after claiming
`a`, and swapping `a` and `b` in every subset `N ⊆ F.erase b` turns a win with `insert a M` into a
win with `insert b M`, then `owner` also wins after claiming `b`. -/
theorem OwnerWinsAt.of_swap_claim {a b : C} {p : Side} {F M : Finset C} (ha : a ∈ F) (hb : b ∈ F)
    (hdom : ∀ N ⊆ F.erase b,
      W (N.map (Equiv.swap a b).toEmbedding ∪ insert a M) → W (N ∪ insert b M))
    (h : OwnerWinsAt W p (F.erase a) (insert a M)) :
    OwnerWinsAt W p (F.erase b) (insert b M) := by
  by_cases hab : a = b
  · subst hab; exact h
  let e := (Equiv.swap a b).toEmbedding
  have h' : OwnerWinsAt (fun S => W (S.map e)) p ((F.erase a).map e) ((insert a M).map e) :=
    (ownerWinsAt_map_iff e (fun S => by simp [e, map_swap_involutive])).2 h
  rw [map_swap_erase hab ha hb] at h'
  have := OwnerWinsAt.transfer (W₁ := fun S => W (S.map e)) (W₂ := W)
    (S := (insert a M).map e) (S' := insert b M) (M := ∅)
    (fun N hN hW => by
      simp only [Finset.empty_union] at hN
      refine hdom N hN ?_
      simpa [e, Finset.map_union, map_swap_involutive] using hW) (by simpa using h')
  simpa using this

end SwitchDomination

/-! ### Invariants -/

/-- **Invariants for `owner`**: a property `Good` of positions with `opponent` to move that implies
`W M` when `F = ∅` and can be restored after every `opponent` move `x` by an `owner` reply
(possibly after switch-dominating `x` by `x'`) proves `OwnerWinsAt W .opponent F M`. -/
theorem OwnerWinsAt.of_invariant (Good : Finset C → Finset C → Prop)
    (hfin : ∀ M, Good ∅ M → W M)
    (hstep : ∀ F M, Good F M → F.Nonempty → ∀ x ∈ F,
      ∃ x' ∈ F,
        (∀ N ⊆ F.erase x, W (N.map (Equiv.swap x' x).toEmbedding ∪ M) → W (N ∪ M)) ∧
        ∃ y ∈ F.erase x', Good ((F.erase x').erase y) (insert y M)) :
    ∀ F M, Good F M → OwnerWinsAt W .opponent F M := by
  intro F
  induction h : F.card using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    intro M hG
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact .done rfl (hfin M hG)
    refine .opponent hne fun x hx => ?_
    obtain ⟨x', hx', hdom, y, hy, hG'⟩ := hstep F M hG hne x hx
    refine .of_swap hx' hx hdom (.owner y hy (ih _ ?_ _ rfl _ hG'))
    have h₁ := Finset.card_erase_of_mem hy
    have h₂ := Finset.card_erase_of_mem hx'
    have h₃ := Finset.card_pos.2 hne
    omega

/-- **Invariants for `opponent`**: a property `Good` of positions with `opponent` to move that
implies `W M` when `F = ∅` and admits an `opponent` move after which every `owner` reply restores
`Good` proves `OpponentWinsAt W .opponent F M`. -/
theorem OpponentWinsAt.of_invariant (Good : Finset C → Finset C → Prop)
    (hfin : ∀ M, Good ∅ M → W M)
    (hstep : ∀ F M, Good F M → F.Nonempty →
      ∃ x ∈ F, (F.erase x).Nonempty ∧
        ∀ y ∈ F.erase x, Good ((F.erase x).erase y) (insert y M)) :
    ∀ F M, Good F M → OpponentWinsAt W .opponent F M := by
  intro F
  induction h : F.card using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    intro M hG
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact .done rfl (hfin M hG)
    obtain ⟨x, hx, hne', hG'⟩ := hstep F M hG hne
    refine .opponent x hx (.owner hne' fun y hy => ih _ ?_ _ rfl _ (hG' y hy))
    have h₁ := Finset.card_erase_of_mem hy
    have h₂ := Finset.card_erase_of_mem hx
    have h₃ := Finset.card_pos.2 hne
    omega

/-! ### Monotone winning conditions and endgames -/

section Monotone

/-- If `W` is monotone (upward-closed), holding more cells never hurts `owner`. -/
theorem OwnerWinsAt.mono_win (hW : Monotone W) {p : Side} {F M₁ M₂ : Finset C} (hM : M₁ ⊆ M₂)
    (hw : OwnerWinsAt W p F M₁) : OwnerWinsAt W p F M₂ := by
  have := OwnerWinsAt.transfer (W₁ := W) (W₂ := W) (S := M₁) (S' := M₂) (M := ∅)
    (fun N _ hN => hW (Finset.union_subset_union_right hM) hN) (by simpa using hw)
  simpa using this

private theorem ownerWinsAt_mono_aux (hW : Monotone W) :
    ∀ k : ℕ,
      (∀ p (F M : Finset C) x, F.card = k → x ∈ F → OwnerWinsAt W p F M →
        OwnerWinsAt W p (F.erase x) (insert x M)) ∧
      (∀ (F M : Finset C), F.card = k → OwnerWinsAt W .opponent F M →
        OwnerWinsAt W .owner F M) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hextra : ∀ p (F M : Finset C) x, F.card = k → x ∈ F → OwnerWinsAt W p F M →
        OwnerWinsAt W p (F.erase x) (insert x M) := by
      intro p F M x hcard hx hw
      cases hw with
      | done hF _ => simp [hF] at hx
      | owner y hy hw' =>
        have hlt : (F.erase y).card < k := hcard ▸ Finset.card_erase_lt_of_mem hy
        by_cases hyx : y = x
        · subst hyx
          exact (ih _ hlt).2 (F.erase y) (insert y M) rfl hw'
        · refine .owner y (Finset.mem_erase.2 ⟨hyx, hy⟩) ?_
          have := (ih _ hlt).1 .opponent (F.erase y) (insert y M) x rfl
            (Finset.mem_erase.2 ⟨Ne.symm hyx, hx⟩) hw'
          rwa [Finset.erase_right_comm, Finset.insert_comm] at this
      | opponent _ h =>
        rcases (F.erase x).eq_empty_or_nonempty with hFx | hne
        · have hx' := h x hx
          rw [hFx] at hx'
          cases hx' with
          | done _ hWM => exact .done hFx (hW (Finset.subset_insert x M) hWM)
          | owner _ hy => simp at hy
        · refine .opponent hne fun y hy => ?_
          obtain ⟨hyx, hyF⟩ := Finset.mem_erase.1 hy
          have hlt : (F.erase y).card < k := hcard ▸ Finset.card_erase_lt_of_mem hyF
          have := (ih _ hlt).1 .owner (F.erase y) M x rfl
            (Finset.mem_erase.2 ⟨Ne.symm hyx, hx⟩) (h y hyF)
          rwa [Finset.erase_right_comm] at this
    refine ⟨hextra, fun F M hcard hw => ?_⟩
    cases hw with
    | done hF hWM => exact .done hF hWM
    | opponent hne h =>
      obtain ⟨x, hx⟩ := hne
      exact .owner x hx (hextra .opponent F M x hcard hx (.opponent ⟨x, hx⟩ h))

/-- If `W` is monotone, awarding `owner` a free cell `x ∈ F` never hurts `owner`. -/
theorem OwnerWinsAt.of_extra_cell (hW : Monotone W) {p : Side} {F M : Finset C} {x : C}
    (hx : x ∈ F) (hw : OwnerWinsAt W p F M) : OwnerWinsAt W p (F.erase x) (insert x M) :=
  (ownerWinsAt_mono_aux hW F.card).1 p F M x rfl hx hw

/-- If `W` is monotone, moving first is an advantage for `owner`: winning with `opponent` to move
implies winning with `owner` to move. -/
theorem OwnerWinsAt.of_opponent_turn (hW : Monotone W) {F M : Finset C}
    (hw : OwnerWinsAt W .opponent F M) : OwnerWinsAt W .owner F M :=
  (ownerWinsAt_mono_aux hW F.card).2 F M rfl hw

/-- If `W` is monotone and `W M` already holds, `owner` wins regardless of remaining free cells. -/
theorem OwnerWinsAt.of_done (hW : Monotone W) {p : Side} {F M : Finset C} (hM : W M) :
    OwnerWinsAt W p F M := by
  induction h : F.card using Nat.strong_induction_on generalizing p F M with
  | _ k ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact .done rfl hM
    have hlt : ∀ y ∈ F, (F.erase y).card < k := fun y hy => h ▸ Finset.card_erase_lt_of_mem hy
    cases p with
    | owner =>
      obtain ⟨x, hx⟩ := hne
      exact .owner x hx (ih _ (hlt x hx) (hW (Finset.subset_insert x M) hM) rfl)
    | opponent =>
      exact .opponent hne fun y hy => ih _ (hlt y hy) hM rfl

/-- If `W` is monotone and `W M` already holds, `opponent` wins regardless of remaining cells. -/
theorem OpponentWinsAt.of_done (hW : Monotone W) {p : Side} {F M : Finset C} (hM : W M) :
    OpponentWinsAt W p F M := by
  induction h : F.card using Nat.strong_induction_on generalizing p F M with
  | _ k ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact .done rfl hM
    have hlt : ∀ y ∈ F, (F.erase y).card < k := fun y hy => h ▸ Finset.card_erase_lt_of_mem hy
    cases p with
    | opponent =>
      obtain ⟨x, hx⟩ := hne
      exact .opponent x hx (ih _ (hlt x hx) hM rfl)
    | owner =>
      exact .owner hne fun y hy => ih _ (hlt y hy) (hW (Finset.subset_insert y M) hM) rfl

/-- **One-cell threat for `owner`**: if `W` is monotone and claiming a free cell `c` completes `W`,
`owner` wins when to move. -/
theorem OwnerWinsAt.of_one (hW : Monotone W) {c : C} {F M : Finset C} (hc : c ∈ F)
    (hM : W (insert c M)) : OwnerWinsAt W .owner F M :=
  .owner c hc (.of_done hW hM)

/-- **Double threat (fork) for `owner`**: if `W` is monotone and two distinct free cells `c₁`, `c₂`
each complete `W`, then `owner` wins even with `opponent` to move. -/
theorem OwnerWinsAt.of_two (hW : Monotone W) {c₁ c₂ : C} {F M : Finset C} (hne : c₁ ≠ c₂)
    (h₁ : c₁ ∈ F) (h₂ : c₂ ∈ F) (hW₁ : W (insert c₁ M)) (hW₂ : W (insert c₂ M)) :
    OwnerWinsAt W .opponent F M := by
  refine .opponent ⟨c₁, h₁⟩ fun x _ => ?_
  by_cases hx : x = c₁
  · exact .of_one hW (Finset.mem_erase.2 ⟨hx ▸ hne.symm, h₂⟩) hW₂
  · exact .of_one hW (Finset.mem_erase.2 ⟨Ne.symm hx, h₁⟩) hW₁

/-- **One missing cell for `opponent`**: if `W` is monotone and `W (insert c M)` holds for a free
cell `c`, then `opponent`, to move with an even number of free cells, wins by never claiming `c`. -/
theorem OpponentWinsAt.of_one (hW : Monotone W) {c : C} {F M : Finset C} (hev : Even F.card)
    (hc : c ∈ F) (hM : W (insert c M)) : OpponentWinsAt W .opponent F M := by
  induction h : F.card using Nat.strong_induction_on generalizing F M with
  | _ k ih =>
    subst h
    have h₂ : 1 < F.card := by
      have := Finset.card_pos.2 ⟨c, hc⟩
      obtain ⟨r, hr⟩ := hev
      omega
    obtain ⟨x, hx, hxc⟩ := Finset.exists_mem_ne h₂ c
    refine .opponent x hx (.owner ⟨c, Finset.mem_erase.2 ⟨Ne.symm hxc, hc⟩⟩ fun y hy => ?_)
    by_cases hyc : y = c
    · subst hyc
      exact .of_done hW hM
    have hcard : ((F.erase x).erase y).card = F.card - 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
      omega
    refine ih _ (by omega) ?_ ?_ ?_ rfl
    · rw [hcard]
      obtain ⟨r, hr⟩ := hev
      exact ⟨r - 1, by omega⟩
    · exact Finset.mem_erase.2 ⟨Ne.symm hyc, Finset.mem_erase.2 ⟨Ne.symm hxc, hc⟩⟩
    · exact hW (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) hM

end Monotone

end Cslib.GameTheory.Positional
