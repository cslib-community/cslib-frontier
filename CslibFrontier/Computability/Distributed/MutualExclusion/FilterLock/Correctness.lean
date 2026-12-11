/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.MutualExclusion.FilterLock.Defs
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of Peterson's Bounded-State Filter Lock

This module establishes the inductive level-capacity invariant, mutual exclusion, and finite
progress witness for Peterson's `(n - 1)`-level `n`-process filter lock (`filterLock`,
[Peterson1981], Fig. 3, p. 116):

* Each waiting room `r : Fin (n - 1)` admits at most `n - (r + 1)` processes (`card_at_level_le`),
  and every process in `s.atLevel ℓ` has `(s.level p).val ≥ ℓ` (`atLevel_level_ge`).
* At the final level `ℓ = n - 1`, capacity `n - (n - 1) = 1` yields mutual exclusion
  (`filterLock_mutualExclusion`).
* Inspecting the highest occupied waiting room (`filterLock_step_progress`) yields an enabled
  finite trying-only execution reaching `CriticalSection` (`filterLock_exists_cs_execution`, a
  finite progress witness; fair-execution progress across infinite runs with a sequenced room scan
  remains open in #7296).

## Main results

* `Cslib.Distributed.MutualExclusion.atLevel_level_ge`,
  `Cslib.Distributed.MutualExclusion.card_at_level_le`: inductive level-capacity bounds for
  Peterson's Fig. 3 protocol.
* `Cslib.Distributed.MutualExclusion.filterLock_mutualExclusion`: mutual exclusion for `filterLock`
  ([Peterson1981], Fig. 3, p. 116).
* `Cslib.Distributed.MutualExclusion.filterLock_step_progress`,
  `Cslib.Distributed.MutualExclusion.filterLock_exists_cs_execution`: single-step potential
  progress and finite trying-only execution witness reaching `CriticalSection` (#7296).

## References

* [G. L. Peterson, *Myths About the Mutual Exclusion Problem*][Peterson1981]
-/

public section

namespace Cslib.Distributed.MutualExclusion

open Cslib

/-! ### Filter lock inductive invariants, capacity bound, and mutual exclusion -/

/-- Process has set `victim[r]` (or passed room `r`) and has not exited `.cs`. -/
private def FilterPhase.atOrAboveRoom {n : ℕ} (r : Fin (n - 1)) : FilterPhase n → Bool
  | .remainder => false
  | .ready ℓ => decide (r.val + 1 ≤ ℓ.val)
  | .writeVictim r' => decide (r.val < r'.val)
  | .waitRoom r' _ => decide (r.val ≤ r'.val)
  | .cs => true

private def atRoomSet {n : ℕ} (s : FilterState n) (r : Fin (n - 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun p => (s.phase p).atOrAboveRoom r = true)

private def aboveRoomSet {n : ℕ} (s : FilterState n) (r : Fin (n - 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun p => (s.phase p).aboveRoom r = true)

private theorem aboveRoom_imp_atOrAboveRoom {n : ℕ} {ph : FilterPhase n} {r : Fin (n - 1)}
    (h : ph.aboveRoom r = true) : ph.atOrAboveRoom r = true := by
  unfold FilterPhase.aboveRoom FilterPhase.atOrAboveRoom at *
  cases ph <;> simp_all
  omega

private theorem aboveRoomSet_subset_atRoomSet {n : ℕ} (s : FilterState n) (r : Fin (n - 1)) :
    aboveRoomSet s r ⊆ atRoomSet s r := by
  intro p hp
  simp only [aboveRoomSet, atRoomSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact aboveRoom_imp_atOrAboveRoom hp

private theorem nextAfterRoom_atOrAbove {n : ℕ} (r r' : Fin (n - 1)) :
    (nextAfterRoom r).atOrAboveRoom r' = decide (r'.val ≤ r.val) := by
  by_cases h : r.val + 2 < n <;> simp [nextAfterRoom, h, FilterPhase.atOrAboveRoom]
  omega

private theorem nextAfterRoom_above {n : ℕ} (r r' : Fin (n - 1)) :
    (nextAfterRoom r).aboveRoom r' = decide (r'.val ≤ r.val) := by
  by_cases h : r.val + 2 < n <;> simp [nextAfterRoom, h, FilterPhase.aboveRoom]
  omega

private def filterLocalInv {n : ℕ} (s : FilterState n) (p : Fin n) : Prop :=
  match s.phase p with
  | .remainder => (s.level p).val = 0
  | .ready ℓ => (s.level p).val = ℓ.val ∧ (1 < n → ℓ.val + 1 < n)
  | .writeVictim r => (s.level p).val = r.val + 1
  | .waitRoom r cleared => (s.level p).val = r.val + 1 ∧ p ∉ cleared
  | .cs => n ≤ 1 ∨ (s.level p).val = n - 1

private theorem filterLocalInv_level_ge_of_atOrAbove {n : ℕ} {s : FilterState n} {p : Fin n}
    {r : Fin (n - 1)} (hl : filterLocalInv s p) (hat : (s.phase p).atOrAboveRoom r = true) :
    r.val + 1 ≤ (s.level p).val := by
  have hn : 1 < n := by
    have := r.isLt
    omega
  unfold filterLocalInv at hl
  unfold FilterPhase.atOrAboveRoom at hat
  cases hph : s.phase p <;> simp only [hph, decide_eq_true_eq, Bool.false_eq_true] at hl hat <;>
    omega

private theorem filterLocalInv_level_ge_of_above {n : ℕ} {s : FilterState n} {p : Fin n}
    {r : Fin (n - 1)} (hl : filterLocalInv s p) (hab : (s.phase p).aboveRoom r = true) :
    r.val + 1 ≤ (s.level p).val :=
  filterLocalInv_level_ge_of_atOrAbove hl (aboveRoom_imp_atOrAboveRoom hab)

private structure FilterInv {n : ℕ} (s : FilterState n) : Prop where
  local_inv : ∀ p, filterLocalInv s p
  cleared_disjoint : ∀ r cleared, s.phase (s.victim r) = .waitRoom r cleared →
    ∀ q ∈ cleared, q ∉ atRoomSet s r
  victim_unique_above : ∀ r, s.victim r ∈ aboveRoomSet s r →
    ∀ q, q ≠ s.victim r → q ∉ atRoomSet s r
  victim_mem : ∀ r, (atRoomSet s r).Nonempty → s.victim r ∈ atRoomSet s r

private theorem filterInv_init (n : ℕ) : FilterInv (FilterState.init n) where
  local_inv _ := by simp [filterLocalInv, FilterState.init]
  cleared_disjoint r _ h := by simp [FilterState.init] at h
  victim_unique_above r h := by simp [aboveRoomSet, FilterState.init, FilterPhase.aboveRoom] at h
  victim_mem := by
    rintro r ⟨p, hp⟩
    simp [atRoomSet, FilterState.init, FilterPhase.atOrAboveRoom] at hp

private inductive FilterStepShape {n : ℕ} (s : FilterState n) :
    FilterAction n → FilterState n → Prop where
  | reqCS (p : Fin n) :
      s.phase p = .remainder →
      FilterStepShape s (.requestCS p)
        { s with phase := Function.update s.phase p (.ready ⟨0, p.pos⟩) }
  | csOne (p : Fin n) (ℓ : Fin n) :
      s.phase p = .ready ℓ → ¬ (ℓ.val + 1 < n) →
      FilterStepShape s (.enterCSOne p) { s with phase := Function.update s.phase p .cs }
  | setLv (p : Fin n) (ℓ : Fin n) (h : ℓ.val + 1 < n) :
      s.phase p = .ready ℓ →
      FilterStepShape s (.setLevel p)
        { s with
          phase := Function.update s.phase p (.writeVictim ⟨ℓ.val, by omega⟩)
          level := Function.update s.level p ⟨ℓ.val + 1, h⟩ }
  | setVic (p : Fin n) (r : Fin (n - 1)) :
      s.phase p = .writeVictim r →
      FilterStepShape s (.setVictim p)
        { s with
          phase := Function.update s.phase p (.waitRoom r ∅)
          victim := Function.update s.victim r p }
  | passVic (p : Fin n) (r : Fin (n - 1)) (cl : Finset (Fin n)) :
      s.phase p = .waitRoom r cl → s.victim r ≠ p →
      FilterStepShape s (.checkVictim p)
        { s with phase := Function.update s.phase p (nextAfterRoom r) }
  | spinVic (p : Fin n) (r : Fin (n - 1)) (cl : Finset (Fin n)) :
      s.phase p = .waitRoom r cl → FilterStepShape s (.checkVictim p) s
  | passLv (p target : Fin n) (r : Fin (n - 1)) (cl : Finset (Fin n)) :
      s.phase p = .waitRoom r cl → target ≠ p → (s.level target).val < r.val + 1 →
      insert target cl = Finset.univ.erase p →
      FilterStepShape s (.checkLevel p target)
        { s with phase := Function.update s.phase p (nextAfterRoom r) }
  | recLv (p target : Fin n) (r : Fin (n - 1)) (cl : Finset (Fin n)) :
      s.phase p = .waitRoom r cl → target ≠ p → (s.level target).val < r.val + 1 →
      insert target cl ≠ Finset.univ.erase p →
      FilterStepShape s (.checkLevel p target)
        { s with phase := Function.update s.phase p (.waitRoom r (insert target cl)) }
  | spinLv (p target : Fin n) (r : Fin (n - 1)) (cl : Finset (Fin n)) :
      s.phase p = .waitRoom r cl → FilterStepShape s (.checkLevel p target) s
  | exit (p : Fin n) :
      s.phase p = .cs →
      FilterStepShape s (.exitCS p)
        { s with
          phase := Function.update s.phase p .remainder
          level := Function.update s.level p ⟨0, p.pos⟩ }

private theorem filterStepShape_of_step {n : ℕ} {s s' : FilterState n} {μ : FilterAction n}
    (htr : filterStep? s μ = some s') : FilterStepShape s μ s' := by
  cases μ <;> dsimp only [filterStep?] at htr
  · obtain ⟨hph, ⟨rfl⟩⟩ := Option.ite_none_right_eq_some.mp htr
    exact .reqCS _ hph
  · rename_i p
    cases hph : s.phase p <;>
      simp only [hph, Option.ite_none_right_eq_some, reduceCtorEq] at htr
    obtain ⟨hlt, ⟨rfl⟩⟩ := htr
    exact .csOne p _ hph hlt
  · rename_i p
    cases hph : s.phase p <;>
      simp only [hph, Option.dite_none_right_eq_some, reduceCtorEq] at htr
    obtain ⟨hlt, ⟨rfl⟩⟩ := htr
    exact .setLv p _ hlt hph
  · rename_i p
    cases hph : s.phase p <;> simp only [hph, Option.some.injEq, reduceCtorEq] at htr
    exact htr ▸ .setVic p _ hph
  · rename_i p
    cases hph : s.phase p <;> simp only [hph, reduceCtorEq] at htr
    split_ifs at htr with hvne <;> simp only [Option.some.injEq] at htr
    exacts [htr ▸ .passVic p _ _ hph hvne, htr ▸ .spinVic p _ _ hph]
  · rename_i p target
    cases hph : s.phase p <;> simp only [hph, reduceCtorEq] at htr
    obtain ⟨htp, htr⟩ := Option.ite_none_right_eq_some.mp htr
    split_ifs at htr with hlv hall <;> simp only [Option.some.injEq] at htr
    exacts [htr ▸ .passLv p target _ _ hph htp hlv hall,
      htr ▸ .recLv p target _ _ hph htp hlv hall, htr ▸ .spinLv p target _ _ hph]
  · obtain ⟨hph, ⟨rfl⟩⟩ := Option.ite_none_right_eq_some.mp htr
    exact .exit _ hph

private theorem filterStep_frame {n : ℕ} {s s' : FilterState n} {μ : FilterAction n}
    (htr : filterStep? s μ = some s') {q : Fin n} (hq : μ.actor ≠ q) :
    s'.phase q = s.phase q ∧ s'.level q = s.level q := by
  cases filterStepShape_of_step htr <;>
    first
    | exact ⟨rfl, rfl⟩
    | (simp only [FilterAction.actor, ne_eq] at hq
       simp [Function.update_of_ne (Ne.symm hq)])

private theorem filterLocalInv_nextAfterRoom {n : ℕ} {s : FilterState n} {p : Fin n}
    {r : Fin (n - 1)} {cl : Finset (Fin n)} (hl : filterLocalInv s p)
    (hph : s.phase p = .waitRoom r cl) :
    filterLocalInv { s with phase := Function.update s.phase p (nextAfterRoom r) } p := by
  simp only [filterLocalInv, hph, Function.update_self] at hl ⊢
  have := r.isLt
  by_cases h2 : r.val + 2 < n <;> simp [nextAfterRoom, h2, hl.1]
  omega

private theorem filterLocalInv_step {n : ℕ} {s s' : FilterState n} {μ : FilterAction n}
    (hloc : ∀ q, filterLocalInv s q) (htr : filterStep? s μ = some s') (q : Fin n) :
    filterLocalInv s' q := by
  have hl := hloc q
  by_cases hact : μ.actor = q
  · cases filterStepShape_of_step htr with
    | spinVic | spinLv => exact hl
    | passVic p r _ hph _ | passLv p _ r _ hph _ _ _ =>
      simp only [FilterAction.actor] at hact
      subst hact
      exact filterLocalInv_nextAfterRoom hl hph
    | recLv p _ r _ hph hqp _ _ =>
      simp only [FilterAction.actor] at hact
      subst hact
      simp only [filterLocalInv, hph, Function.update_self] at hl ⊢
      exact ⟨hl.1, by simp [Ne.symm hqp, hl.2]⟩
    | setLv p _ _ _ | exit p _ =>
      simp only [FilterAction.actor] at hact
      subst hact
      simp only [filterLocalInv, Function.update_self]
    | reqCS p hph | csOne p _ hph _ | setVic p _ hph =>
      simp only [FilterAction.actor] at hact
      subst hact
      simp only [filterLocalInv, hph, Function.update_self, Finset.notMem_empty,
        not_false_eq_true, and_true] at hl ⊢
      omega
  · obtain ⟨hph, hlv⟩ := filterStep_frame htr hact
    unfold filterLocalInv at hl ⊢
    rwa [hph, hlv]

private theorem filter_update_eq {n : ℕ} (P : FilterPhase n → Bool) (f : Fin n → FilterPhase n)
    (p : Fin n) (ph' : FilterPhase n) (h : P ph' = P (f p)) :
    (Finset.univ.filter fun q => P (Function.update f p ph' q)) =
      Finset.univ.filter fun q => P (f q) :=
  Finset.filter_apply_update_of_iff Finset.univ (fun _ ph => P ph = true) f ph' (by simp [h])

private theorem filter_update_false {n : ℕ} (P : FilterPhase n → Bool) (f : Fin n → FilterPhase n)
    (p : Fin n) (ph' : FilterPhase n) (h : P ph' = false) :
    (Finset.univ.filter fun q => P (Function.update f p ph' q)) =
      (Finset.univ.filter fun q => P (f q)).erase p :=
  Finset.filter_apply_update_of_neg Finset.univ (fun _ ph => P ph = true) f ph' (by simp [h])

private theorem filterInv_of_unchanged_rooms {n : ℕ} {s : FilterState n} {p : Fin n}
    {ph' : FilterPhase n} {lv' : Fin n → Fin n}
    (hinv : FilterInv s)
    (hloc' : ∀ q, filterLocalInv { s with phase := Function.update s.phase p ph', level := lv' } q)
    (hnw : ∀ r cl, ph' = .waitRoom r cl → s.victim r = p → ∀ q ∈ cl, q ∉ atRoomSet s r)
    (hat : ∀ r, ph'.atOrAboveRoom r = (s.phase p).atOrAboveRoom r)
    (hab : ∀ r, ph'.aboveRoom r = (s.phase p).aboveRoom r) :
    FilterInv { s with phase := Function.update s.phase p ph', level := lv' } := by
  let s₁ : FilterState n := { s with phase := Function.update s.phase p ph', level := lv' }
  have hat_eq : ∀ r, atRoomSet s₁ r = atRoomSet s r := fun r =>
    filter_update_eq (·.atOrAboveRoom r) s.phase p ph' (hat r)
  have hab_eq : ∀ r, aboveRoomSet s₁ r = aboveRoomSet s r := fun r =>
    filter_update_eq (·.aboveRoom r) s.phase p ph' (hab r)
  refine ⟨hloc', fun r cleared hw => ?_, fun r hv q hne => ?_, fun r hne => ?_⟩
  · rw [hat_eq r]
    by_cases hvp : s.victim r = p
    · exact hnw r cleared (by simpa only [s₁, hvp, Function.update_self] using hw) hvp
    · exact hinv.cleared_disjoint r cleared
        (by simpa only [s₁, Function.update_of_ne hvp] using hw)
  · exact hat_eq r ▸ hinv.victim_unique_above r (hab_eq r ▸ hv) q hne
  · exact hat_eq r ▸ hinv.victim_mem r (hat_eq r ▸ hne)

/-- Clearing step shared by `checkLevel`: after `p` in room `r` with victim `p` reads a lower level
of `target`, every process in `insert target cl` is still outside `atRoomSet s r`. -/
private theorem FilterInv.insert_cleared_disjoint {n : ℕ} {s : FilterState n} (hinv : FilterInv s)
    {p target : Fin n} {r : Fin (n - 1)} {cl : Finset (Fin n)} (hph : s.phase p = .waitRoom r cl)
    (hvp : s.victim r = p) (hlv : (s.level target).val < r.val + 1) :
    ∀ q ∈ insert target cl, q ∉ atRoomSet s r := by
  intro q hq hmem
  rcases Finset.mem_insert.mp hq with rfl | hq
  · have := filterLocalInv_level_ge_of_atOrAbove (hinv.local_inv q) (Finset.mem_filter.mp hmem).2
    omega
  · exact hinv.cleared_disjoint r cl (hvp.symm ▸ hph) q hq hmem

private theorem filterInv_of_passRoom {n : ℕ} {s : FilterState n} {p : Fin n}
    {r₀ : Fin (n - 1)} {cleared₀ : Finset (Fin n)}
    (hinv : FilterInv s) (hph : s.phase p = .waitRoom r₀ cleared₀)
    (hloc' : ∀ q, filterLocalInv { s with phase := Function.update s.phase p (nextAfterRoom r₀) } q)
    (hvic_case : s.victim r₀ = p → ∀ q, q ≠ p → q ∉ atRoomSet s r₀) :
    FilterInv { s with phase := Function.update s.phase p (nextAfterRoom r₀) } := by
  let s₁ : FilterState n := { s with phase := Function.update s.phase p (nextAfterRoom r₀) }
  have hat_all : ∀ r, atRoomSet s₁ r = atRoomSet s r := fun r =>
    filter_update_eq (·.atOrAboveRoom r) s.phase p _ (by
      rw [hph, nextAfterRoom_atOrAbove]
      rfl)
  have hab_ne : ∀ r ≠ r₀, aboveRoomSet s₁ r = aboveRoomSet s r := fun r hr =>
    filter_update_eq (·.aboveRoom r) s.phase p _ (by
      have := Fin.val_ne_of_ne hr
      rw [hph, nextAfterRoom_above]
      simp only [FilterPhase.aboveRoom, decide_eq_decide]
      omega)
  refine ⟨hloc', ?_, ?_, ?_⟩
  · intro r cleared hw
    rw [hat_all r]
    dsimp only [s₁] at hw
    have hvp : s.victim r ≠ p := by
      rintro rfl
      rw [Function.update_self] at hw
      unfold nextAfterRoom at hw
      split at hw <;> cases hw
    rw [Function.update_of_ne hvp] at hw
    exact hinv.cleared_disjoint r cleared hw
  · intro r hv q hne
    rw [hat_all r]
    by_cases hrr : r = r₀
    · subst hrr
      by_cases hvp : s.victim r = p
      · exact hvic_case hvp q (hvp ▸ hne)
      · have hv_old : s.victim r ∈ aboveRoomSet s r := by
          simpa only [aboveRoomSet, Finset.mem_filter, Finset.mem_univ, true_and, s₁,
            Function.update_of_ne hvp] using hv
        exact hinv.victim_unique_above r hv_old q hne
    · exact hinv.victim_unique_above r (hab_ne r hrr ▸ hv) q hne
  · exact fun r hne => hat_all r ▸ hinv.victim_mem r (hat_all r ▸ hne)

private theorem filterInv_of_setVictim {n : ℕ} {s : FilterState n} {p : Fin n} {r₀ : Fin (n - 1)}
    (hinv : FilterInv s) (hph : s.phase p = .writeVictim r₀)
    (hloc' : ∀ q, filterLocalInv
      { s with
        phase := Function.update s.phase p (.waitRoom r₀ ∅)
        victim := Function.update s.victim r₀ p } q) :
    FilterInv
      { s with
        phase := Function.update s.phase p (.waitRoom r₀ ∅)
        victim := Function.update s.victim r₀ p } := by
  let s₁ : FilterState n := { s with
    phase := Function.update s.phase p (.waitRoom r₀ ∅)
    victim := Function.update s.victim r₀ p }
  have hat_ne : ∀ r ≠ r₀, atRoomSet s₁ r = atRoomSet s r := fun r hr =>
    filter_update_eq (·.atOrAboveRoom r) s.phase p _ (by
      have := Fin.val_ne_of_ne hr
      simp only [hph, FilterPhase.atOrAboveRoom, decide_eq_decide]
      omega)
  have hat_eq_r₀ : atRoomSet s₁ r₀ = insert p (atRoomSet s r₀) := by
    ext q
    by_cases hqp : q = p <;> simp [atRoomSet, s₁, hqp, FilterPhase.atOrAboveRoom]
  have hab_all : ∀ r, aboveRoomSet s₁ r = aboveRoomSet s r := fun r =>
    filter_update_eq (·.aboveRoom r) s.phase p _ (by simp [hph, FilterPhase.aboveRoom])
  refine ⟨hloc', ?_, ?_, ?_⟩
  · intro r cleared hw
    rcases eq_or_ne r r₀ with rfl | hrr
    · simp only [Function.update_self, FilterPhase.waitRoom.injEq] at hw
      rcases hw with ⟨_, rfl⟩
      exact fun q hq => absurd hq (Finset.notMem_empty q)
    · rw [hat_ne r hrr]
      simp only [Function.update_of_ne hrr] at hw
      have hvp : s.victim r ≠ p := fun heq => by
        simp only [heq, Function.update_self, FilterPhase.waitRoom.injEq] at hw
        exact hrr hw.1.symm
      rw [Function.update_of_ne hvp] at hw
      exact hinv.cleared_disjoint r cleared hw
  · intro r hv
    rw [hab_all r] at hv
    rcases eq_or_ne r r₀ with rfl | hrr
    · simp [aboveRoomSet, hph, FilterPhase.aboveRoom] at hv
    · rw [hat_ne r hrr]
      simp only [Function.update_of_ne hrr] at hv ⊢
      exact hinv.victim_unique_above r hv
  · intro r hne
    rcases eq_or_ne r r₀ with rfl | hrr
    · simp [hat_eq_r₀, s₁]
    · rw [hat_ne r hrr] at hne ⊢
      simpa only [s₁, Function.update_of_ne hrr] using hinv.victim_mem r hne

private theorem filterInv_of_exit {n : ℕ} {s : FilterState n} {p : Fin n}
    (hinv : FilterInv s) (hph : s.phase p = .cs)
    (hloc' : ∀ q, filterLocalInv
      { s with
        phase := Function.update s.phase p .remainder
        level := Function.update s.level p ⟨0, p.pos⟩ } q) :
    FilterInv
      { s with
        phase := Function.update s.phase p .remainder
        level := Function.update s.level p ⟨0, p.pos⟩ } := by
  let s₁ : FilterState n := { s with
    phase := Function.update s.phase p .remainder
    level := Function.update s.level p ⟨0, p.pos⟩ }
  have hat_erase : ∀ r, atRoomSet s₁ r = (atRoomSet s r).erase p := fun r =>
    filter_update_false (·.atOrAboveRoom r) s.phase p _ rfl
  have hab_erase : ∀ r, aboveRoomSet s₁ r = (aboveRoomSet s r).erase p := fun r =>
    filter_update_false (·.aboveRoom r) s.phase p _ rfl
  refine ⟨hloc', ?_, ?_, ?_⟩
  · intro r cleared hw
    rw [hat_erase r]
    dsimp only [s₁] at hw
    have hvp : s.victim r ≠ p := by
      rintro rfl
      rw [Function.update_self] at hw
      cases hw
    rw [Function.update_of_ne hvp] at hw
    intro q hq hmem
    exact hinv.cleared_disjoint r cleared hw q hq (Finset.mem_of_mem_erase hmem)
  · intro r hv q hne hmem
    exact hinv.victim_unique_above r (Finset.mem_of_mem_erase (hab_erase r ▸ hv)) q hne
      (Finset.mem_of_mem_erase (hat_erase r ▸ hmem))
  · intro r ⟨q, hq⟩
    rw [hat_erase r] at hq ⊢
    obtain ⟨hqp, hq_at⟩ := Finset.mem_erase.mp hq
    have hvp : s.victim r ≠ p := by
      intro heq
      have hp_above : s.victim r ∈ aboveRoomSet s r := by
        simp [aboveRoomSet, heq, hph, FilterPhase.aboveRoom]
      exact hinv.victim_unique_above r hp_above q (heq ▸ hqp) hq_at
    exact Finset.mem_erase.mpr ⟨hvp, hinv.victim_mem r ⟨q, hq_at⟩⟩

private theorem filterInv_step {n : ℕ} {s s' : FilterState n} {μ : FilterAction n}
    (hinv : FilterInv s) (htr : filterStep? s μ = some s') : FilterInv s' := by
  have hloc' : ∀ q, filterLocalInv s' q := filterLocalInv_step hinv.local_inv htr
  cases filterStepShape_of_step htr with
  | reqCS p hph =>
    exact filterInv_of_unchanged_rooms hinv hloc' (fun _ _ h => by cases h)
      (fun r => by simp [hph, FilterPhase.atOrAboveRoom])
      (fun r => by simp [hph, FilterPhase.aboveRoom])
  | csOne p ℓ hph hnot =>
    have hl := hinv.local_inv p
    unfold filterLocalInv at hl
    rw [hph] at hl
    have hn1 : n ≤ 1 := by
      by_contra hgt
      exact hnot (hl.2 (by omega))
    exact ⟨hloc', fun r => (by have := r.isLt; omega),
      fun r => (by have := r.isLt; omega), fun r => (by have := r.isLt; omega)⟩
  | setLv p ℓ hlt hph =>
    exact filterInv_of_unchanged_rooms hinv hloc' (fun _ _ h => by cases h)
      (fun r => by
        rw [hph]
        simp only [FilterPhase.atOrAboveRoom, decide_eq_decide]
        omega)
      (fun r => by
        rw [hph]
        simp only [FilterPhase.aboveRoom, decide_eq_decide]
        omega)
  | setVic p r₀ hph => exact filterInv_of_setVictim hinv hph hloc'
  | passVic p r₀ cleared₀ hph hvne =>
    exact filterInv_of_passRoom hinv hph hloc' fun hvp => absurd hvp hvne
  | spinVic | spinLv => exact hinv
  | passLv p target r₀ cleared₀ hph _ hlv_lt hall_cl =>
    refine filterInv_of_passRoom hinv hph hloc' fun hvp q hqp => ?_
    refine hinv.insert_cleared_disjoint hph hvp hlv_lt q ?_
    rw [hall_cl]
    exact Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩
  | recLv p target r₀ cleared₀ hph _ hlv_lt _ =>
    refine filterInv_of_unchanged_rooms hinv hloc' ?_
      (fun _ => by
        rw [hph]
        rfl)
      (fun _ => by
        rw [hph]
        rfl)
    rintro r cl ⟨⟩ hvp
    exact hinv.insert_cleared_disjoint hph hvp hlv_lt
  | exit p hph => exact filterInv_of_exit hinv hph hloc'

private theorem FilterState.Reachable.filterInv {n : ℕ} {s : FilterState n}
    (hr : s.Reachable) : FilterInv s := by
  obtain ⟨μs, hmtr⟩ := hr
  exact LTS.mtrInv_of_trInv (lts := filterLock n) (fun _ _ _ htr hi => filterInv_step hi htr)
    _ _ _ hmtr (filterInv_init n)

/-- Every process in `s.atLevel ℓ` has `(s.level p).val ≥ ℓ`. -/
theorem atLevel_level_ge {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    {ℓ : ℕ} {p : Fin n} (hp : p ∈ s.atLevel ℓ) : ℓ ≤ (s.level p).val := by
  cases ℓ with
  | zero => exact Nat.zero_le _
  | succ k =>
    simp only [FilterState.atLevel] at hp
    split at hp
    · rename_i hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact filterLocalInv_level_ge_of_above (hr.filterInv.local_inv p) hp
    · exact absurd hp (Finset.notMem_empty p)

private theorem atRoomSet_subset_prev {n : ℕ} (s : FilterState n) (r : Fin (n - 1)) :
    atRoomSet s r ⊆ s.atLevel r.val := by
  intro p hp
  rcases hr0 : r.val with _ | k
  · simp [FilterState.atLevel]
  · have hk : k < n - 1 := by
      have := r.isLt
      omega
    simp only [FilterState.atLevel, hk, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [atRoomSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    unfold FilterPhase.atOrAboveRoom at hp
    unfold FilterPhase.aboveRoom
    (cases hph : s.phase p <;> simp_all) <;> omega

/-- Inductive level-capacity invariant (proof infrastructure for Peterson's Fig. 3 protocol,
[Peterson1981], p. 116): in every reachable state of `filterLock n`, for every level `ℓ < n`, at
most `n - ℓ` processes belong to `s.atLevel ℓ` (having reached `level ≥ ℓ` and passed all waiting
rooms `< ℓ`). -/
theorem card_at_level_le {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    (ℓ : ℕ) (hℓ : ℓ < n) : (s.atLevel ℓ).card ≤ n - ℓ := by
  have hinv := hr.filterInv
  induction ℓ with
  | zero => simp [FilterState.atLevel]
  | succ k ih =>
    have hk : k < n - 1 := by omega
    let r : Fin (n - 1) := ⟨k, hk⟩
    have hprev : (s.atLevel r.val).card ≤ n - k := ih (by omega)
    rw [FilterState.atLevel, dite_eq_left_of_eq_true (eq_true hk)]
    change (aboveRoomSet s r).card ≤ n - (k + 1)
    rcases (aboveRoomSet s r).eq_empty_or_nonempty with hne | hne
    · simp [hne]
    have hab_at := aboveRoomSet_subset_atRoomSet s r
    have hv_at : s.victim r ∈ atRoomSet s r := hinv.victim_mem r (hne.mono hab_at)
    by_cases hv_ab : s.victim r ∈ aboveRoomSet s r
    · have hsub : aboveRoomSet s r ⊆ {s.victim r} := fun q hq => Finset.mem_singleton.mpr <|
        by_contra fun hne_q => hinv.victim_unique_above r hv_ab q hne_q (hab_at hq)
      finset_card
    · finset_card [atRoomSet_subset_prev s r]

/-- **Mutual Exclusion for Peterson's Filter Lock** ([Peterson1981], Fig. 3, p. 116): in every
reachable state of `filterLock n`, at most one process is in `CriticalSection`. -/
theorem filterLock_mutualExclusion {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    {p q : Fin n} (hp : s.inCS p) (hq : s.inCS q) : p = q := by
  by_cases hn2 : n ≤ 1
  · exact Fin.ext (by omega)
  · have hn1 : n - 1 = (n - 2) + 1 := by omega
    have hmem {x : Fin n} (hx : s.phase x = .cs) : x ∈ s.atLevel (n - 1) := by
      rw [hn1, FilterState.atLevel, dite_eq_left_of_eq_true (eq_true (by omega : n - 2 < n - 1))]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hx, FilterPhase.aboveRoom]⟩
    exact Finset.card_le_one.mp ((card_at_level_le hr (n - 1) (by omega)).trans (by omega))
      p (hmem hp) q (hmem hq)

/-! ### Deadlock freedom of Peterson's filter lock -/

private theorem potential_le {n : ℕ} (s : FilterState n) :
    s.potential ≤ n * (n * (n + 2)) := by
  unfold FilterState.potential
  have hterm : ∀ p : Fin n, (s.phase p).potential ≤ n * (n + 2) := fun p => by
    cases s.phase p with
    | remainder => exact Nat.zero_le _
    | ready ℓ =>
      simp only [FilterPhase.potential]
      nlinarith [ℓ.isLt]
    | writeVictim r =>
      have hr : r.val + 1 ≤ n := by omega
      simp only [FilterPhase.potential]
      nlinarith
    | waitRoom r cleared =>
      have hr : r.val + 2 ≤ n := by omega
      simp only [FilterPhase.potential]
      nlinarith [(Finset.card_le_univ cleared).trans_eq (Fintype.card_fin n)]
    | cs => exact le_rfl
  calc Finset.univ.sum (fun p => (s.phase p).potential)
      ≤ Finset.univ.sum (fun _ : Fin n => n * (n + 2)) := Finset.sum_le_sum fun p _ => hterm p
    _ = n * (n * (n + 2)) := by simp

private theorem potential_update_gt {n : ℕ} {s s' : FilterState n} {p : Fin n}
    {ph' : FilterPhase n} (hupd : s'.phase = Function.update s.phase p ph')
    (hlt : (s.phase p).potential < ph'.potential) :
    s.potential < s'.potential := by
  have h := Finset.sum_apply_update_add_of_mem (Finset.mem_univ p)
    (fun _ (ph : FilterPhase n) => ph.potential) s.phase ph'
  unfold FilterState.potential
  rw [hupd]
  omega

private theorem nextAfterRoom_potential_gt {n : ℕ} (r : Fin (n - 1)) (c : ℕ) (hc : c < n) :
    r.val * (n + 2) + 3 + c < (nextAfterRoom r).potential := by
  have hr : r.val + 2 ≤ n := by omega
  unfold nextAfterRoom
  split
  · simp only [FilterPhase.potential]
    ring_nf
    omega
  · simp only [FilterPhase.potential]
    nlinarith

/-- When some process is trying and none is in `.ready` or `.writeVictim`, there is a highest
occupied waiting room `r_max` together with an occupant `p₁` in `r_max`. -/
private theorem exists_max_waitRoom {n : ℕ} {s : FilterState n}
    (htry : ∃ p, s.isTrying p)
    (h_imm : ∀ p, (∀ ℓ, s.phase p ≠ .ready ℓ) ∧ ∀ r, s.phase p ≠ .writeVictim r) :
    ∃ r_max p₁ cl₁, s.phase p₁ = .waitRoom r_max cl₁ ∧
      ∀ q r_q cl_q, s.phase q = .waitRoom r_q cl_q → r_q ≤ r_max := by
  obtain ⟨p₀, hp₀_try⟩ := htry
  let waitRoomOf : FilterPhase n → Option (Fin (n - 1))
    | .waitRoom r _ => some r
    | _ => none
  obtain ⟨r₀, cl₀, hp₀_ph⟩ : ∃ r cl, s.phase p₀ = .waitRoom r cl := by
    unfold FilterState.isTrying FilterPhase.isTrying at hp₀_try
    cases hph : s.phase p₀ with
    | remainder | cs => simp [hph] at hp₀_try
    | ready ℓ => exact absurd hph ((h_imm p₀).1 ℓ)
    | writeVictim r => exact absurd hph ((h_imm p₀).2 r)
    | waitRoom r cl => exact ⟨r, cl, rfl⟩
  let occRooms : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun r => ∃ q, waitRoomOf (s.phase q) = some r
  have hocc_ne : occRooms.Nonempty :=
    ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, p₀, by simp [waitRoomOf, hp₀_ph]⟩⟩
  let r_max := occRooms.max' hocc_ne
  obtain ⟨p₁, cl₁, hp₁_ph⟩ : ∃ p cl, s.phase p = .waitRoom r_max cl := by
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (Finset.max'_mem occRooms hocc_ne)).2
    cases hph : s.phase p with
    | waitRoom r cl =>
      simp only [waitRoomOf, hph, Option.some.injEq] at hp
      exact ⟨p, cl, hph.trans (congrArg (FilterPhase.waitRoom · cl) hp)⟩
    | _ => simp [waitRoomOf, hph] at hp
  exact ⟨r_max, p₁, cl₁, hp₁_ph, fun q r_q cl_q hph_q => Finset.le_max' occRooms r_q
    (Finset.mem_filter.mpr ⟨Finset.mem_univ r_q, q, by simp [waitRoomOf, hph_q]⟩)⟩

/-- Wait-room progress step: when no process is in `.ready`, `.writeVictim`, or `.cs`, an occupant
of the highest occupied waiting room either leaves via `.checkVictim` or records a witness via
`.checkLevel`, strictly increasing `FilterState.potential`. -/
private theorem filterLock_step_progress_waitRoom {n : ℕ} {s : FilterState n}
    (hinv : FilterInv s) (htry : ∃ p, s.isTrying p) (hno_cs : ∀ p, ¬ s.inCS p)
    (h_imm : ∀ p, (∀ ℓ, s.phase p ≠ .ready ℓ) ∧ ∀ r, s.phase p ≠ .writeVictim r) :
    ∃ μ s', s.isTrying μ.actor ∧ (filterLock n).Tr s μ s' ∧
      s.potential < s'.potential := by
  obtain ⟨r_max, p₁, cl₁, hp₁_ph, hmax⟩ := exists_max_waitRoom htry h_imm
  have hnot_mem (p : Fin n) (cl : Finset (Fin n)) (hp_ph : s.phase p = .waitRoom r_max cl) :
      p ∉ cl := by
    have hl := hinv.local_inv p
    simp only [filterLocalInv, hp_ph] at hl
    exact hl.2
  by_cases hex_nonvic : ∃ p cl, s.phase p = .waitRoom r_max cl ∧ s.victim r_max ≠ p
  · obtain ⟨p, cl, hp_ph, hvne⟩ := hex_nonvic
    refine ⟨.checkVictim p,
      { s with phase := Function.update s.phase p (nextAfterRoom r_max) }, ?_, ?_, ?_⟩
    · simp [FilterAction.actor, FilterState.isTrying, hp_ph, FilterPhase.isTrying]
    · simp [filterLock, filterStep?, hp_ph, hvne]
    · refine potential_update_gt rfl ?_
      simpa only [hp_ph, FilterPhase.potential] using nextAfterRoom_potential_gt r_max cl.card
        ((Finset.card_lt_univ_of_notMem (hnot_mem p cl hp_ph)).trans_eq (Fintype.card_fin n))
  · push Not at hex_nonvic
    have hlv_lt_all : ∀ q, q ≠ p₁ → (s.level q).val < r_max.val + 1 := by
      intro q hqp₁
      have hl_q := hinv.local_inv q
      cases hph_q : s.phase q with
      | remainder =>
        simp only [filterLocalInv, hph_q] at hl_q
        omega
      | ready ℓ => exact absurd hph_q ((h_imm q).1 ℓ)
      | writeVictim r => exact absurd hph_q ((h_imm q).2 r)
      | cs => exact absurd hph_q (hno_cs q)
      | waitRoom r_q cl_q =>
        simp only [filterLocalInv, hph_q] at hl_q
        have hr_le : r_q ≤ r_max := hmax q r_q cl_q hph_q
        have hr_ne : r_q ≠ r_max := fun heq =>
          hqp₁ ((hex_nonvic q cl_q (heq ▸ hph_q)).symm.trans (hex_nonvic p₁ cl₁ hp₁_ph))
        have := Fin.lt_def.mp (lt_of_le_of_ne hr_le hr_ne)
        omega
    obtain ⟨q, hqp₁, hq⟩ : ∃ q, q ≠ p₁ ∧ (q ∉ cl₁ ∨ insert q cl₁ = Finset.univ.erase p₁) := by
      by_cases hex : ∃ q, q ≠ p₁ ∧ q ∉ cl₁
      · exact hex.imp fun _ h => ⟨h.1, .inl h.2⟩
      · push Not at hex
        have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by
          have := r_max.isLt
          omega)
        obtain ⟨q, hqp₁⟩ := exists_ne p₁
        refine ⟨q, hqp₁, .inr (Finset.ext fun x => ?_)⟩
        by_cases hx : x = p₁ <;> simp [hx, Ne.symm hqp₁, hnot_mem p₁ cl₁ hp₁_ph, hex]
    have hlv_q := hlv_lt_all q hqp₁
    let nextPh := if insert q cl₁ = Finset.univ.erase p₁ then nextAfterRoom r_max
      else .waitRoom r_max (insert q cl₁)
    refine ⟨.checkLevel p₁ q, { s with phase := Function.update s.phase p₁ nextPh },
      ?_, ?_, potential_update_gt rfl ?_⟩
    · simp [FilterAction.actor, FilterState.isTrying, hp₁_ph, FilterPhase.isTrying]
    · dsimp only [nextPh]
      split_ifs with hall_cl <;>
        simp only [filterLock, filterStep?, hp₁_ph, hqp₁, hlv_q, hall_cl, ne_eq,
          not_false_eq_true, ↓reduceIte]
    · dsimp only [nextPh]
      split_ifs with hall_cl <;> simp only [hp₁_ph, FilterPhase.potential]
      · exact nextAfterRoom_potential_gt r_max cl₁.card
          ((Finset.card_lt_univ_of_notMem (hnot_mem p₁ cl₁ hp₁_ph)).trans_eq (Fintype.card_fin n))
      · finset_card [hq.resolve_right hall_cl]

/-- Single-step potential-progress lemma (proof infrastructure for
`filterLock_exists_cs_execution`): in any reachable state where the set of trying processes is
nonempty and no process is in `CriticalSection`, some trying process has an enabled step (advancing
from `.ready`/`.writeVictim`, passing the highest occupied waiting room `r_max` when not
`victim[r_max]`, or recording a lower-level witness at `r_max` when it is the unique occupant) that
strictly increases `FilterState.potential` without waking any remainder process. -/
theorem filterLock_step_progress {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    (htry : ∃ p, s.isTrying p) (hno_cs : ∀ p, ¬ s.inCS p) :
    ∃ μ s', s.isTrying μ.actor ∧ (filterLock n).Tr s μ s' ∧
      s.potential < s'.potential := by
  by_cases h_imm : ∃ p, (∃ ℓ, s.phase p = .ready ℓ) ∨ (∃ r, s.phase p = .writeVictim r)
  · rcases h_imm with ⟨p, ⟨ℓ, hph⟩ | ⟨r, hph⟩⟩
    · by_cases hlt : ℓ.val + 1 < n
      · refine ⟨.setLevel p,
          { s with
            phase := Function.update s.phase p (.writeVictim ⟨ℓ.val, by omega⟩)
            level := Function.update s.level p ⟨ℓ.val + 1, hlt⟩ }, ?_, ?_, ?_⟩
        · simp [FilterAction.actor, FilterState.isTrying, hph, FilterPhase.isTrying]
        · simp [filterLock, filterStep?, hph, hlt]
        · exact potential_update_gt rfl (by simp [hph, FilterPhase.potential])
      · refine ⟨.enterCSOne p,
          { s with phase := Function.update s.phase p .cs }, ?_, ?_, ?_⟩
        · simp [FilterAction.actor, FilterState.isTrying, hph, FilterPhase.isTrying]
        · simp [filterLock, filterStep?, hph, hlt]
        · refine potential_update_gt rfl ?_
          simp only [hph, FilterPhase.potential]
          nlinarith [ℓ.isLt]
    · refine ⟨.setVictim p,
        { s with
          phase := Function.update s.phase p (.waitRoom r ∅)
          victim := Function.update s.victim r p }, ?_, ?_, ?_⟩
      · simp [FilterAction.actor, FilterState.isTrying, hph, FilterPhase.isTrying]
      · simp [filterLock, filterStep?, hph]
      · exact potential_update_gt rfl (by simp [hph, FilterPhase.potential])
  · push Not at h_imm
    exact filterLock_step_progress_waitRoom hr.filterInv htry hno_cs h_imm

private theorem trying_step_leads_to_trying_or_cs {n : ℕ} {s s' : FilterState n}
    {μ : FilterAction n} (htry_act : s.isTrying μ.actor) (htr : (filterLock n).Tr s μ s') :
    s'.isTrying μ.actor ∨ s'.inCS μ.actor := by
  have hnext : ∀ (p : Fin n) (r : Fin (n - 1)),
      FilterState.isTrying { s with phase := Function.update s.phase p (nextAfterRoom r) } p ∨
        FilterState.inCS { s with phase := Function.update s.phase p (nextAfterRoom r) } p := by
    intro p r
    unfold nextAfterRoom
    split
    · exact Or.inl (by simp [FilterState.isTrying, FilterPhase.isTrying])
    · exact Or.inr (by simp [FilterState.inCS])
  cases filterStepShape_of_step htr with
  | reqCS p hph | exit p hph =>
    simp [FilterAction.actor, FilterState.isTrying, hph, FilterPhase.isTrying] at htry_act
  | csOne p => exact Or.inr (by simp [FilterAction.actor, FilterState.inCS])
  | setLv p | setVic p | recLv p =>
    exact Or.inl (by simp [FilterAction.actor, FilterState.isTrying, FilterPhase.isTrying])
  | passVic p r | passLv p _ r => exact hnext p r
  | spinVic | spinLv => exact Or.inl htry_act

/-- **Finite Progress Witness for `filterLock`**: from any reachable state where at least one
process is trying (`∃ p, s.isTrying p`), there exists **an** enabled finite execution stepping only
trying processes (never waking `.remainder` processes or exiting `.cs`) that reaches a state with a
process in `CriticalSection`.

This provides an existential finite execution witness (which may schedule several trying
processes, can be empty if some process is already in `.cs`, and only promises that some process is
in `.cs` at the end), rather than progress across all fair infinite executions (`OmegaExecution`),
which requires sequencing the waiting-room scan (#7296). -/
theorem filterLock_exists_cs_execution {n : ℕ} {s : FilterState n} (hr : s.Reachable)
    (htry : ∃ p, s.isTrying p) :
    ∃ μs s', (filterLock n).MTr s μs s' ∧
      (∀ μ ∈ μs, ∀ p, μ ≠ .requestCS p ∧ μ ≠ .exitCS p) ∧
      (∃ p, s'.inCS p) := by
  let remaining (s : FilterState n) := n * (n * (n + 2)) - s.potential
  induction s using (_root_.measure remaining).wf.induction
  rename_i s ih
  by_cases hex_cs : ∃ p, s.inCS p
  · exact ⟨[], s, .refl, fun _ h => (List.not_mem_nil h).elim, hex_cs⟩
  push Not at hex_cs
  obtain ⟨μ, s', htry_act, htr, hpot_lt⟩ := filterLock_step_progress hr htry hex_cs
  have hμ_clean : ∀ p, μ ≠ .requestCS p ∧ μ ≠ .exitCS p := by
    refine fun p => ⟨?_, ?_⟩ <;> rintro rfl <;> cases filterStepShape_of_step htr <;>
      next hph =>
        simp [FilterAction.actor, FilterState.isTrying, hph, FilterPhase.isTrying] at htry_act
  rcases trying_step_leads_to_trying_or_cs htry_act htr with htry' | hcs'
  · have hbound := potential_le s'
    obtain ⟨μs, s'', hmtr, hclean, hcs''⟩ :=
      ih s' (show remaining s' < remaining s by
        dsimp only [remaining]
        omega)
        (hr.step htr) ⟨μ.actor, htry'⟩
    exact ⟨μ :: μs, s'', .stepL htr hmtr, List.forall_mem_cons.mpr ⟨hμ_clean, hclean⟩, hcs''⟩
  · exact ⟨[μ], s', .single (filterLock n) htr, List.forall_mem_singleton.mpr hμ_clean,
      ⟨μ.actor, hcs'⟩⟩

end Cslib.Distributed.MutualExclusion
