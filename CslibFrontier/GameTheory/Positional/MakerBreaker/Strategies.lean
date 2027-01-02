/-
Copyright (c) 2027 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.MakerBreaker
import Mathlib.Data.List.Flatten

/-!
# Pairings, greedy moves and forced replies in Maker-Breaker games

Three strategic principles for Maker-Breaker positions `(F, M)` (free cells `F`, Maker's cells
`M`), in the form used in hardness reductions for Maker-Breaker games [Galliot2025]:

* **Pairings** (`Cslib.GameTheory.Positional.BreakerWinsAt.of_isPairing`; [Galliot2025],
  Lemma 2.1): if the free cells contain disjoint pairs such that every winning set that Maker can
  still complete contains one of them, Breaker wins whoever moves, by answering each claim of a
  paired cell with its twin.
* **Greedy moves** (`Cslib.GameTheory.Positional.makerWinsAt_iff_of_greedy`; [Galliot2025],
  Definition 2.2 and Lemma 2.3): if Maker's claim `x` leaves Breaker only one reply `y` that does
  not lose, and every winning set containing `y` contains `x`, then Maker, to move, may assume that
  Maker claims `x` and Breaker claims `y`.
* **Forced replies** (`Cslib.GameTheory.Positional.makerWinsAt_breaker_iff_of_threat`): if Maker
  threatens to complete a winning set with a free cell `c`, Breaker, to move, may assume that
  Breaker claims `c`.

The hypotheses are weaker than in the source: a greedy move asks only that the other replies lose
for Breaker, not that Maker wins within a given number of moves.

## Main definitions

* `Cslib.GameTheory.Positional.IsPairing`: a pairing of a Maker-Breaker position.

## Main results

* `Cslib.GameTheory.Positional.BreakerWinsAt.of_isPairing`: pairing strategies for Breaker.
* `Cslib.GameTheory.Positional.makerWinsAt_iff_of_greedy`: greedy moves for Maker.
* `Cslib.GameTheory.Positional.makerWinsAt_breaker_iff_of_threat`: forced replies for Breaker.

## References

* [F. Galliot, *4-uniform Maker-Breaker and Maker-Maker games are PSPACE-complete*][Galliot2025]
-/

public section

namespace Cslib.GameTheory.Positional

variable {C J : Type*} [DecidableEq C] {W : J → Finset C}

/-- `IsPairing W F M P`: the list `P` is a *pairing* of the position with free cells `F` and
Maker's cells `M` ([Galliot2025], Section 2.1): its pairs consist of distinct free cells, no cell
lies in two pairs, and every winning set that Maker can still complete, one inside `M ∪ F`, contains
a pair. -/
structure IsPairing (W : J → Finset C) (F M : Finset C) (P : List (C × C)) : Prop where
  /-- No cell occurs twice in the pairs. -/
  nodup : (P.flatMap fun π => [π.1, π.2]).Nodup
  /-- The cells of the pairs are free. -/
  mem : ∀ π ∈ P, π.1 ∈ F ∧ π.2 ∈ F
  /-- Every winning set that Maker can still complete contains a pair. -/
  cover : ∀ j, W j ⊆ M ∪ F → ∃ π ∈ P, π.1 ∈ W j ∧ π.2 ∈ W j

namespace IsPairing

variable {F M : Finset C} {P : List (C × C)}

/-- The two cells of a pair are distinct. -/
private theorem fst_ne_snd (h : IsPairing W F M P) {π : C × C} (hπ : π ∈ P) : π.1 ≠ π.2 := by
  simpa using (List.nodup_flatMap.1 h.nodup).1 π hπ

/-- Two pairs that share a cell are equal. -/
private theorem eq_of_mem (h : IsPairing W F M P) {π π' : C × C} (hπ : π ∈ P) (hπ' : π' ∈ P)
    {x : C} (hx : x = π.1 ∨ x = π.2) (hx' : x = π'.1 ∨ x = π'.2) : π = π' := by
  by_contra hne
  have : Std.Symm (Function.onFun List.Disjoint fun π : C × C => [π.1, π.2]) :=
    ⟨fun _ _ h => h.symm⟩
  exact (List.nodup_flatMap.1 h.nodup).2.forall hπ hπ' hne (by simpa using hx : x ∈ [π.1, π.2])
    (by simpa using hx' : x ∈ [π'.1, π'.2])

/-- The pairs avoiding the cells `x` and `y`. -/
private def avoid (P : List (C × C)) (x y : C) : List (C × C) :=
  P.filter fun π => π.1 ≠ x ∧ π.2 ≠ x ∧ π.1 ≠ y ∧ π.2 ≠ y

private theorem nodup_avoid (h : IsPairing W F M P) (x y : C) :
    ((avoid P x y).flatMap fun π => [π.1, π.2]).Nodup :=
  h.nodup.sublist (List.filter_sublist.flatMap _)

/-- After Breaker claims `y`, the pairs avoiding `y` are a pairing. -/
private theorem erase (h : IsPairing W F M P) (hFM : Disjoint F M) (y : C) :
    IsPairing W (F.erase y) M (avoid P y y) := by
  refine ⟨h.nodup_avoid y y, fun π hπ => ?_, fun j hj => ?_⟩
  · obtain ⟨hπ, hne⟩ := List.mem_filter.1 hπ
    simp only [decide_eq_true_eq] at hne
    exact ⟨Finset.mem_erase.2 ⟨hne.1, (h.mem π hπ).1⟩, Finset.mem_erase.2 ⟨hne.2.1, (h.mem π hπ).2⟩⟩
  obtain ⟨π, hπ, h₁, h₂⟩ := h.cover j (hj.trans (Finset.union_subset_union_right
    (Finset.erase_subset _ _)))
  have hy : ∀ c, c ∈ F → c ∈ W j → c ≠ y := by
    rintro c hc hcW rfl
    rcases Finset.mem_union.1 (hj hcW) with hcM | hcF
    · exact Finset.disjoint_left.1 hFM hc hcM
    · exact (Finset.mem_erase.1 hcF).1 rfl
  refine ⟨π, List.mem_filter.2 ⟨hπ, ?_⟩, h₁, h₂⟩
  have := hy _ (h.mem π hπ).1 h₁
  have := hy _ (h.mem π hπ).2 h₂
  simp_all

/-- After Maker claims `x` and Breaker claims `y`, where `y` is the twin of `x` if `x` is paired,
the pairs avoiding `x` and `y` are a pairing. -/
private theorem claim (h : IsPairing W F M P) (hFM : Disjoint F M) {x y : C} (hx : x ∈ F)
    (hy : y ∈ F) (hxy : x ≠ y) (htwin : ∀ π ∈ P, (x = π.1 ∨ x = π.2) → (y = π.1 ∨ y = π.2)) :
    IsPairing W ((F.erase x).erase y) (insert x M) (avoid P x y) := by
  refine ⟨h.nodup_avoid x y, fun π hπ => ?_, fun j hj => ?_⟩
  · obtain ⟨hπ, hne⟩ := List.mem_filter.1 hπ
    simp only [decide_eq_true_eq] at hne
    exact ⟨Finset.mem_erase.2 ⟨hne.2.2.1, Finset.mem_erase.2 ⟨hne.1, (h.mem π hπ).1⟩⟩,
      Finset.mem_erase.2 ⟨hne.2.2.2, Finset.mem_erase.2 ⟨hne.2.1, (h.mem π hπ).2⟩⟩⟩
  have hsub : W j ⊆ M ∪ F := fun c hc => by
    rcases Finset.mem_union.1 (hj hc) with hcM | hcF
    · rcases Finset.mem_insert.1 hcM with rfl | hcM
      · exact Finset.mem_union_right _ hx
      · exact Finset.mem_union_left _ hcM
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcF))
  obtain ⟨π, hπ, h₁, h₂⟩ := h.cover j hsub
  have hyW : y ∉ W j := fun hyW => by
    rcases Finset.mem_union.1 (hj hyW) with hyM | hyF
    · rcases Finset.mem_insert.1 hyM with e | hyM
      · exact hxy e.symm
      · exact Finset.disjoint_left.1 hFM hy hyM
    · exact (Finset.mem_erase.1 hyF).1 rfl
  have hyπ : ¬ (y = π.1 ∨ y = π.2) := by rintro (rfl | rfl) <;> contradiction
  have hxπ : ¬ (x = π.1 ∨ x = π.2) := fun hxπ => hyπ (htwin π hπ hxπ)
  refine ⟨π, List.mem_filter.2 ⟨hπ, ?_⟩, h₁, h₂⟩
  simp only [not_or] at hxπ hyπ
  simp only [ne_eq, decide_eq_true_eq]
  exact ⟨Ne.symm hxπ.1, Ne.symm hxπ.2, Ne.symm hyπ.1, Ne.symm hyπ.2⟩

end IsPairing

/-- **Pairing strategy** ([Galliot2025], Lemma 2.1): a position with a pairing is won by Breaker,
whoever moves. Breaker answers each claim of a paired cell with its twin, and otherwise claims an
arbitrary free cell. -/
theorem BreakerWinsAt.of_isPairing {p : MakerBreakerRole} {F M : Finset C} {P : List (C × C)}
    (hFM : Disjoint F M) (h : IsPairing W F M P) : BreakerWinsAt W p F M := by
  induction hk : F.card using Nat.strong_induction_on generalizing p F M P with
  | _ k ih =>
    have hlt : ∀ x ∈ F, ∀ y, ((F.erase x).erase y).card < k ∧ (F.erase x).card < k :=
      fun x hx y => ⟨hk ▸ (Finset.card_erase_le).trans_lt (Finset.card_erase_lt_of_mem hx),
        hk ▸ Finset.card_erase_lt_of_mem hx⟩
    have hdisj : ∀ x y, Disjoint ((F.erase x).erase y) (insert x M) := fun x y =>
      Finset.disjoint_insert_right.2 ⟨by simp, Finset.disjoint_of_subset_left
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hFM⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · refine .done rfl fun j hj => ?_
      obtain ⟨π, hπ, -⟩ := h.cover j (by simpa using hj)
      exact absurd (h.mem π hπ).1 (Finset.notMem_empty _)
    cases p with
    | maker =>
      refine OpponentWinsAt.owner hne fun x hx => ?_
      by_cases hP : ∃ π ∈ P, x = π.1 ∨ x = π.2
      · obtain ⟨π, hπ, hxπ⟩ := hP
        have hπne := h.fst_ne_snd hπ
        obtain ⟨y, hyπ, hyx, hyF⟩ : ∃ y, (y = π.1 ∨ y = π.2) ∧ x ≠ y ∧ y ∈ F := by
          rcases hxπ with rfl | rfl
          · exact ⟨π.2, .inr rfl, hπne, (h.mem π hπ).2⟩
          · exact ⟨π.1, .inl rfl, Ne.symm hπne, (h.mem π hπ).1⟩
        refine .opponent y (Finset.mem_erase.2 ⟨Ne.symm hyx, hyF⟩) ?_
        refine ih _ (hlt x hx y).1 (p := .maker) (hdisj x y) (h.claim hFM hx hyF hyx ?_) rfl
        intro π' hπ' hxπ'
        exact h.eq_of_mem hπ hπ' hxπ hxπ' ▸ hyπ
      · have htwin : ∀ π ∈ P, (x = π.1 ∨ x = π.2) → ∀ y : C, y = π.1 ∨ y = π.2 :=
          fun π hπ hxπ => absurd ⟨π, hπ, hxπ⟩ hP
        rcases (F.erase x).eq_empty_or_nonempty with he | ⟨y, hy⟩
        · refine .done he fun j hj => ?_
          obtain ⟨π, hπ, h₁, -⟩ := h.cover j fun c hc => by
            rcases Finset.mem_insert.1 (hj hc) with rfl | hcM
            · exact Finset.mem_union_right _ hx
            · exact Finset.mem_union_left _ hcM
          rcases Finset.mem_insert.1 (hj h₁) with e | hM
          · exact hP ⟨π, hπ, .inl e.symm⟩
          · exact Finset.disjoint_left.1 hFM (h.mem π hπ).1 hM
        obtain ⟨hyx, hyF⟩ := Finset.mem_erase.1 hy
        exact .opponent y hy (ih _ (hlt x hx y).1 (p := .maker) (hdisj x y)
          (h.claim hFM hx hyF (Ne.symm hyx) fun π hπ hxπ => htwin π hπ hxπ y) rfl)
    | breaker =>
      obtain ⟨y, hy⟩ := hne
      exact .opponent y hy (ih _ (hlt y hy y).2 (p := .maker)
        (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hFM)
        (by simpa [IsPairing.avoid] using h.erase hFM y) rfl)

/-- **Greedy moves** ([Galliot2025], Definition 2.2 and Lemma 2.3): suppose that every winning set
containing the free cell `y` contains the free cell `x`, and that after Maker claims `x`, every
Breaker reply other than `y` loses for Breaker. Then Maker, to move, wins exactly when Maker wins
after claiming `x` and Breaker replying `y`. -/
theorem makerWinsAt_iff_of_greedy {x y : C} {F M : Finset C} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x ≠ y) (hxM : x ∉ M) (hdom : ∀ j, y ∈ W j → x ∈ W j)
    (hwin : ∀ z ∈ F, z ≠ x → z ≠ y → MakerWinsAt W .maker ((F.erase x).erase z) (insert x M)) :
    MakerWinsAt W .maker F M ↔ MakerWinsAt W .maker ((F.erase x).erase y) (insert x M) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · by_contra hn
    have hb := BreakerWinsAt.of_pair hxy (by simp) (by simp) (fun N hN hb j hj => hb j ?_)
      (not_makerWinsAt_iff.1 hn)
    · rw [Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩), Finset.insert_erase hx]
        at hb
      exact not_makerWinsAt_iff.2 hb hw
    intro c hc
    by_cases hyW : y ∈ W j
    · have hxN := Finset.mem_of_mem_insert_of_ne (hj (hdom j hyW)) hxy
      rcases Finset.mem_union.1 (hN hxN) with hxM' | hxF
      · exact absurd hxM' hxM
      · simp at hxF
    · have hcy : c ≠ y := fun e => hyW (e ▸ hc)
      exact Finset.mem_insert_of_mem (Finset.mem_of_mem_insert_of_ne (hj hc) hcy)
  · refine .owner x hx (.opponent ⟨y, Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩⟩ fun z hz => ?_)
    obtain ⟨hzx, hzF⟩ := Finset.mem_erase.1 hz
    by_cases hzy : z = y
    · exact hzy ▸ hw
    · exact hwin z hzF hzx hzy

/-- **Forced replies**: if Maker threatens to complete a winning set by claiming the free cell `c`,
then with Breaker to move, Maker wins exactly when Maker wins after Breaker claims `c`. -/
theorem makerWinsAt_breaker_iff_of_threat {j : J} {c : C} {F M : Finset C} (hc : c ∈ F)
    (hj : W j ⊆ insert c M) :
    MakerWinsAt W .breaker F M ↔ MakerWinsAt W .maker (F.erase c) M := by
  refine ⟨fun h => ?_, fun h => .opponent ⟨c, hc⟩ fun z hz => ?_⟩
  · change OwnerWinsAt _ .opponent F M at h
    cases h with
    | done hF _ => simp [hF] at hc
    | opponent _ h => exact h c hc
  · by_cases hzc : z = c
    · exact hzc ▸ h
    · exact MakerWinsAt.of_one (Finset.mem_erase.2 ⟨Ne.symm hzc, hc⟩) hj

/-- On the cells `1` and `2` with the single winning set `{1, 2}`, the pairing `{1, 2}` makes
Breaker win even with Maker to move; with Maker holding `1`, Breaker must claim `2`. -/
private example :
    BreakerWinsAt (fun _ : Fin 1 => ({1, 2} : Finset ℕ)) .maker {1, 2} ∅ ∧
      (MakerWinsAt (fun _ : Fin 1 => ({1, 2} : Finset ℕ)) .breaker {2, 3} {1} ↔
        MakerWinsAt (fun _ : Fin 1 => ({1, 2} : Finset ℕ)) .maker {3} {1}) :=
  ⟨.of_isPairing (P := [(1, 2)]) (by decide) ⟨by decide, by decide, by decide⟩,
    makerWinsAt_breaker_iff_of_threat (W := fun _ : Fin 1 => ({1, 2} : Finset ℕ)) (j := 0)
      (c := 2) (by decide) (by decide)⟩

/-- A winning set containing a cell that is neither free nor Maker's needs no pair: the empty
pairing wins for Breaker. -/
private example :
    BreakerWinsAt (fun _ : Fin 1 => ({1, 2} : Finset ℕ)) .breaker {1} ∅ :=
  .of_isPairing (P := []) (by decide) ⟨by decide, by decide, by decide⟩

/-- Greedy move: with the winning sets `{1, 2}` and `{1, 3}`, Maker claiming `1` forks, so Maker,
to move, wins exactly when Maker wins after claiming `1` and Breaker replying `2`. -/
private example :
    MakerWinsAt (fun j : Fin 2 => if j = 0 then ({1, 2} : Finset ℕ) else {1, 3}) .maker
        {1, 2, 3} ∅ ↔
      MakerWinsAt (fun j : Fin 2 => if j = 0 then ({1, 2} : Finset ℕ) else {1, 3}) .maker
        {3} {1} := by
  refine makerWinsAt_iff_of_greedy (x := 1) (y := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun z hz hz1 hz2 => ?_
  have hz3 : z = 3 := by simp at hz; omega
  subst hz3
  exact MakerWinsAt.of_one (j := 0) (c := 2) (by decide) (by decide)

end Cslib.GameTheory.Positional
